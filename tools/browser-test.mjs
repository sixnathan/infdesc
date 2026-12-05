// Drives the Lean runtime in a real browser through dist/dev.html (built from web/dev.js) and
// measures what the game depends on:
//   - cold boot: page load -> Lean up -> first document checked (fresh profile, nothing cached)
//   - boot without a level, then opening a level with the same imports (must not restart)
//   - goals at a position, error diagnostics, `sorry` warning
//   - edit -> diagnostics latency (didChange sent -> Lean reports the version done)
//   - level switch latency (whole document replaced, same imports)
//   - with library packs in the build: prefetch, world switch (different imports -> restart),
//     and a warm boot that reads everything from the Cache API
// Usage: node tools/browser-test.mjs [url-of-dev-page, e.g. https://infdesc.sixnathan.com/dev] [--headed] [--console] [--browser=chromium|firefox|webkit]
import { chromium, firefox, webkit } from 'playwright';
import { mkdtemp, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { serve } from '../scripts/serve.mjs';

const args = process.argv.slice(2);
const engine = { chromium, firefox, webkit }[args.find((a) => a.startsWith('--browser='))?.split('=')[1] ?? 'chromium'];
let url = args.find((a) => a.startsWith('http'));
let server;
if (!url) {
	server = await serve(8799);
	url = 'http://localhost:8799/dev';
}
const step = (s) => process.stderr.write(`  · ${s}\n`);
const median = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)];
const round = (x) => Math.round(x);
const failures = [];
const check = (ok, what) => {
	if (!ok) failures.push(what);
	step(`${ok ? 'ok  ' : 'FAIL'} ${what}`);
};

// A persistent profile, so the Cache API survives between pages (the warm-boot case).
const profile = await mkdtemp(path.join(tmpdir(), 'infdesc-browser-test-'));
const context = await engine.launchPersistentContext(profile, { headless: !args.includes('--headed') });
const report = { browser: `${engine.name()} ${context.browser()?.version() ?? ''}`.trim() };

async function open(query) {
	const page = await context.newPage();
	page.on('pageerror', (e) => console.log('pageerror', e.message));
	page.on('console', (m) => (m.type() === 'error' || args.includes('--console')) && console.log('console', m.text()));
	const t0 = Date.now();
	await page.goto(url + query);
	return { page, t0 };
}

// Runs `fn` in the page with the server as `lean`; returns its result.
const inPage = (page, fn, arg) => page.evaluate(({ src, arg }) => new Function('lean', 'arg', `return (${src})(lean, arg)`)(window.__lean, arg), { src: fn.toString(), arg });

// Sets the document, waits until Lean has checked it, and returns the ms that took (in page time).
const setDoc = (page, text) =>
	inPage(
		page,
		async (lean, text) => {
			const t = performance.now();
			const v = lean.setDocument(text);
			const r = await lean.processed(v);
			return { ms: performance.now() - t, version: r.version, wanted: v, diagnostics: r.diagnostics };
		},
		text
	);
const edit = (page, text) =>
	inPage(
		page,
		async (lean, text) => {
			const t = performance.now();
			const v = lean.change(text);
			const r = await lean.processed(v);
			return { ms: performance.now() - t, version: r.version, wanted: v, diagnostics: r.diagnostics };
		},
		text
	);
const errors = (ds) => ds.filter((d) => d.severity === 1);
const events = (page) => page.evaluate(() => window.__events);

try {
	// ---- Init only ------------------------------------------------------------------------
	const { page, t0 } = await open('?boot=');
	await page.waitForFunction(() => window.__events.some((e) => e.type === 'ready'), null, { timeout: 180000 });
	const firstDone = await inPage(page, (lean) => lean.processed(1).then(() => performance.now() - window.__t0));
	report.coldBoot = {
		toReadyMs: round((await events(page)).find((e) => e.type === 'ready').at),
		toFirstCheckedMs: round(firstDone),
		wallMs: Date.now() - t0,
		timings: await inPage(page, (lean) => lean.timings)
	};
	step(`cold boot ${report.coldBoot.toFirstCheckedMs} ms`);

	const levelA = 'theorem t (p : Prop) (hp : p) : p := by\n  exact hp\n';
	const open1 = await setDoc(page, levelA);
	report.openLevelAfterBootMs = round(open1.ms);
	check(errors(open1.diagnostics).length === 0, `level A checks without errors (${JSON.stringify(open1.diagnostics.map((d) => d.message))})`);
	check(!(await events(page)).some((e) => e.type === 'restart'), 'opening a level after boot did not restart Lean');

	const goals = await inPage(page, (lean) => lean.goals(1, 2));
	report.goals = goals?.goals;
	check(goals?.goals?.length === 1 && /hp : p\n⊢ p/.test(goals.goals[0]), `goals before exact: ${JSON.stringify(goals?.goals)}`);
	const after = await inPage(page, (lean) => lean.goals(1, 10));
	check(after && after.goals.length === 0, `no goals after exact: ${JSON.stringify(after?.goals)}`);

	// Edit -> diagnostics, alternately breaking and fixing the proof.
	const editMs = [];
	for (let i = 0; i < 10; i++) {
		const bad = i % 2 === 0;
		const r = await edit(page, bad ? levelA.replace('exact hp', 'exact hq') : levelA);
		const errs = errors(r.diagnostics);
		if (bad ? !errs.some((d) => /unknown identifier/i.test(d.message)) : errs.length) check(false, `edit ${i}: ${JSON.stringify(r.diagnostics.map((d) => d.message))}`);
		if (r.version !== r.wanted) check(false, `edit ${i}: wanted version ${r.wanted}, got ${r.version}`);
		editMs.push(round(r.ms));
	}
	report.editToDiagnosticsMs = { median: median(editMs), all: editMs };
	check(true, `edit -> diagnostics median ${median(editMs)} ms`);

	const sorry = await edit(page, levelA.replace('exact hp', 'sorry'));
	check(sorry.diagnostics.some((d) => d.severity === 2 && /sorry/.test(d.message)), 'sorry gives a warning');
	check((await inPage(page, (lean) => lean.diagnostics(lean.doneVersion)?.length)) === sorry.diagnostics.length, 'diagnostics(version) matches processed()');

	// Burst of edits while Lean is busy: held changes, the last version wins.
	const burst = await inPage(
		page,
		async (lean, base) => {
			const t = performance.now();
			let v;
			for (let i = 0; i < 20; i++) v = lean.change(base.replace('exact hp', `have h${i} : True := trivial\n  exact hp`));
			const r = await lean.processed(v);
			return { ms: performance.now() - t, version: r.version, wanted: v, errors: r.diagnostics.filter((d) => d.severity === 1).length, text: lean.text.includes('h19') };
		},
		levelA
	);
	check(burst.version === burst.wanted && burst.errors === 0 && burst.text, `burst of 20 edits settles on the last (${round(burst.ms)} ms)`);
	report.burstOf20EditsMs = round(burst.ms);

	// Level switch: same imports, a different theorem each time.
	const switchMs = [];
	for (let i = 0; i < 8; i++) {
		const doc = i % 2 ? levelA : `theorem t${i} (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  · exact hp\n  · exact hq\n`;
		const r = await setDoc(page, doc);
		if (errors(r.diagnostics).length) check(false, `switch ${i}: ${JSON.stringify(r.diagnostics.map((d) => d.message))}`);
		switchMs.push(round(r.ms));
	}
	report.levelSwitchMs = { median: median(switchMs), all: switchMs };
	// processed() resolves with the diagnostics it has; none may arrive for a version afterwards.
	const late = await page.evaluate(() => {
		const done = new Set();
		const late = [];
		for (const e of window.__order) {
			if (e[0] === 'processed') done.add(e[1]);
			else if (done.has(e[1])) late.push(e[1]);
		}
		return late;
	});
	check(late.length === 0, `no diagnostics after a version was reported processed (${late.join(',')})`);
	check(!(await events(page)).some((e) => e.type === 'restart'), `level switches without restart, median ${median(switchMs)} ms`);

	// ---- library packs (worlds with imports) ------------------------------------------------
	const lib = await page.evaluate(async () => {
		const lean = window.__lean;
		const m = await lean.loadManifest();
		const url = lean.libraryUrl(m);
		if (!url) return null;
		const index = await (await fetch(url)).json();
		return Object.keys(index.modules);
	});
	if (!lib) step('no library packs in this build: skipping world-switch tests');
	else {
		// Prefer the game's own library; otherwise a small module of whatever is packed.
		const mod = ['GameKit', 'Mathlib.Tactic', 'Std.Data.HashMap.Basic'].find((m) => lib.includes(m)) ?? lib[0];
		report.worldModule = mod;
		const status = await inPage(page, (lean, mod) => lean.packStatus([mod]).then((s) => ({ ...s, missing: s.missing.length })), mod);
		const pre = await inPage(
			page,
			async (lean, mod) => {
				const t = performance.now();
				const r = await lean.prefetch([mod]);
				return { ...r, ms: performance.now() - t };
			},
			mod
		);
		report.prefetch = { packs: pre.packs, fetched: pre.fetched, mb: +(pre.bytes / 1e6).toFixed(1), ms: round(pre.ms) };
		check(pre.packs === status.packs && pre.fetched === status.missing, `prefetch ${mod}: ${pre.fetched} packs, ${report.prefetch.mb} MB in ${round(pre.ms)} ms`);
		check(!(await events(page)).some((e) => e.type === 'restart'), 'prefetch did not restart Lean');
		const after = await inPage(page, (lean, mod) => lean.packStatus([mod]).then((s) => s.missing.length), mod);
		check(after === 0, 'prefetched packs are cached');

		const world = `import ${mod}\n\ntheorem w (p : Prop) (hp : p) : p := by\n  exact hp\n`;
		const ws = await setDoc(page, world);
		report.worldSwitchMs = round(ws.ms);
		check(errors(ws.diagnostics).length === 0, `world switch to ${mod}: ${round(ws.ms)} ms, ${JSON.stringify(errors(ws.diagnostics).map((d) => d.message))}`);
		check((await events(page)).filter((e) => e.type === 'restart' && e.reason === 'imports').length === 1, 'world switch restarted Lean once');
		const r2 = await setDoc(page, world.replace('theorem w', 'theorem w2'));
		report.levelSwitchInWorldMs = round(r2.ms);
		check(errors(r2.diagnostics).length === 0, `level switch inside the world: ${round(r2.ms)} ms`);
		const back = await setDoc(page, levelA);
		report.worldSwitchBackToInitMs = round(back.ms);

		// Header change typed into the editor (change(), not setDocument): Lean restarts itself.
		const typed = await edit(page, world);
		check(errors(typed.diagnostics).length === 0, `header edited via change(): recovered (${round(typed.ms)} ms)`);
		report.headerEditRestarts = (await events(page)).filter((e) => e.type === 'restart').map((e) => e.reason);
		await page.close();

		// Boot with a world's header on the landing page, then open its level: no restart.
		const warm = await open(`?boot=${mod}`);
		await warm.page.waitForFunction(() => window.__events.some((e) => e.type === 'ready'), null, { timeout: 180000 });
		const bootDone = await inPage(warm.page, (lean) => lean.processed().then(() => performance.now() - window.__t0));
		const lvl = await setDoc(warm.page, world);
		report.warmBootWithWorld = { toFirstCheckedMs: round(bootDone), openLevelMs: round(lvl.ms), timings: await inPage(warm.page, (lean) => lean.timings) };
		check(errors(lvl.diagnostics).length === 0 && !(await events(warm.page)).some((e) => e.type === 'restart'), `boot(['${mod}']) then open level: no restart, ${round(lvl.ms)} ms`);
		await warm.page.close();
	}

	// Warm boot, Init only: everything from the Cache API.
	const again = await open('?boot=');
	await again.page.waitForFunction(() => window.__events.some((e) => e.type === 'ready'), null, { timeout: 180000 });
	report.warmBootInit = { toFirstCheckedMs: round(await inPage(again.page, (lean) => lean.processed().then(() => performance.now() - window.__t0))), timings: await inPage(again.page, (lean) => lean.timings) };
	await again.page.close();
} catch (error) {
	failures.push(String(error?.stack ?? error));
}

report.failures = failures;
console.log(JSON.stringify(report, null, 2));
await context.close();
await rm(profile, { recursive: true, force: true });
server?.close();
process.exit(failures.length ? 1 : 0);
