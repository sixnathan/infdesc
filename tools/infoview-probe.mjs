// Records what the level page's infoview shows (goal panel, hints, messages, status) at many
// cursor positions in many proof texts, next to what Lean itself answers for the same position
// ($/lean/plainGoal through the page's LeanServer), so the two can be compared.
//
// Usage: node tools/infoview-probe.mjs [--base URL] [--out DIR] [--variants] [--texts FILE] ids...
//   ids: level ids or world ids. Proof texts per level: the sample solution with its hint lines
//   removed; with --variants also every prefix of it (first k top-level steps, plus each prefix
//   ending in an empty bullet `· ` when the next step is a bullet). --texts FILE: a JSON array
//   [{ id, text, name }] instead. Needs `npm run serve` (default base http://localhost:8788/).
//   Writes DIR/<level id>.json (default build/probe/): [{ name, text, positions: [{ line, col,
//   ui: { title, goals, hints, hintButton, messages, status }, lean: { goals } }] }].
import { chromium } from 'playwright';
import { mkdirSync, writeFileSync, readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const args = process.argv.slice(2);
const opt = (k, d) => {
	const i = args.indexOf(k);
	if (i < 0) return d;
	const v = args[i + 1];
	args.splice(i, 2);
	return v;
};
const flag = (k) => {
	const i = args.indexOf(k);
	if (i >= 0) args.splice(i, 1);
	return i >= 0;
};
const base = opt('--base', 'http://localhost:8788/');
const out = opt('--out', join(root, 'build/probe'));
const textsFile = opt('--texts', null);
const variants = flag('--variants');
mkdirSync(out, { recursive: true });

const game = JSON.parse(readFileSync(join(root, 'build/game/game.json'), 'utf8'));
const levels = Object.values(game.levels);
const pick = (ids) => levels.filter((l) => ids.includes(l.id) || ids.includes(l.world));

/** Sample solution without its `hint` commands (their strings may span lines), dedented. */
export function playerSolution(sol) {
	const lines = sol.split('\n');
	const out = [];
	let carry = null; // a bullet whose first command was a hint: it goes on the next kept line
	for (let i = 0; i < lines.length; i++) {
		const m = /^(\s*)((?:·\s*)*)hint\b/.exec(lines[i]);
		if (!m) {
			out.push(carry !== null ? carry + lines[i].trimStart() : lines[i]);
			carry = null;
			continue;
		}
		if (m[2]) carry = carry ?? m[1] + m[2];
		// Skip to the end of the hint's string literal.
		let text = lines[i].slice(lines[i].indexOf('"', m[0].length) + 1);
		for (;;) {
			let end = -1;
			for (let p = 0; p < text.length; p++) {
				if (text[p] === '\\') p++;
				else if (text[p] === '"') {
					end = p;
					break;
				}
			}
			if (end >= 0 || i + 1 >= lines.length) break;
			text = lines[++i];
		}
	}
	const ls = out.join('\n').replace(/^\n+|\n+$/g, '').split('\n');
	const ind = Math.min(...ls.filter((x) => x.trim()).map((x) => x.length - x.trimStart().length));
	return ls.map((x) => x.slice(ind)).join('\n');
}

function textsFor(l) {
	const full = playerSolution(l.solution);
	const res = [{ name: 'full', text: full + '\n' }];
	if (!variants) return res;
	const lines = full.split('\n');
	const tops = lines.map((s, i) => (/^\S/.test(s) ? i : -1)).filter((i) => i >= 0);
	for (const [k, start] of tops.entries()) {
		if (k === 0) continue;
		const prefix = lines.slice(0, start).join('\n');
		res.push({ name: `prefix-${k}`, text: prefix + '\n' });
		if (lines[start].startsWith('·')) res.push({ name: `prefix-${k}-bullet`, text: prefix + '\n· ' });
	}
	return res;
}

const b = await chromium.launch();
const page = await b.newPage({ viewport: { width: 1400, height: 1000 } });
page.on('pageerror', (e) => console.error('pageerror', e.message));

const idle = async () => {
	await page.waitForFunction(() => !document.querySelector('.stale'), null, { timeout: 120000 });
	await page.waitForTimeout(150);
};
const ui = () =>
	page.evaluate(() => {
		const txt = (s) => document.querySelector(s)?.innerText ?? null;
		return {
			title: txt('.goals-title') ?? txt('.goals .section-title'),
			goals: txt('.goals-view'),
			hints: [...document.querySelectorAll('.hint-card')].map((e) => e.innerText),
			hintButton: txt('.more-help'),
			messages: [...document.querySelectorAll('.msg')].map((e) => e.innerText),
			status: txt('.check-status') ?? txt('.level-status')
		};
	});

async function setText(text) {
	await page.click('.cm-content');
	await page.keyboard.press('Meta+a');
	await page.keyboard.press('Backspace');
	if (text) await page.keyboard.insertText(text);
	await idle();
}

async function moveTo(line, col) {
	// Keyboard navigation (works whatever the editor's internals): to the start, then down/right.
	await page.keyboard.press('Meta+ArrowUp');
	for (let i = 0; i < line; i++) await page.keyboard.press('ArrowDown');
	await page.keyboard.press('Home');
	await page.keyboard.press('Home');
	for (let i = 0; i < col; i++) await page.keyboard.press('ArrowRight');
}

async function stableUi() {
	let prev = JSON.stringify(await ui());
	for (let i = 0; i < 20; i++) {
		await page.waitForTimeout(120);
		const cur = JSON.stringify(await ui());
		if (cur === prev) return JSON.parse(cur);
		prev = cur;
	}
	return JSON.parse(prev);
}

/** Lean's own goals at an editor position (mapped into the full document). */
async function leanGoals(text, line, col) {
	return page.evaluate(
		async ([text, line, col]) => {
			const s = window.__lean;
			const doc = s.text.split('\n');
			const ed = text.split('\n');
			let at = -1;
			outer: for (let k = doc.length - 1; k >= 0; k--) {
				for (let i = 0; i < ed.length; i++) {
					if (!ed[i].trim()) continue;
					if (doc[k + i] === undefined || doc[k + i].trim() !== ed[i].trim()) continue outer;
				}
				at = k;
				break;
			}
			if (at < 0) return { error: 'editor text not found in document' };
			const firstNonEmpty = ed.findIndex((x) => x.trim());
			const indent = doc[at + firstNonEmpty].length - doc[at + firstNonEmpty].trimStart().length - (ed[firstNonEmpty].length - ed[firstNonEmpty].trimStart().length);
			try {
				const g = await s.goals(at + line, indent + col);
				return { goals: g?.goals ?? null, docLine: at + line, docChar: indent + col };
			} catch (e) {
				return { error: String(e) };
			}
		},
		[text, line, col]
	);
}

function positions(text) {
	const ps = [];
	text.split('\n').forEach((l, i) => {
		const set = new Set([0, l.length]);
		const lead = l.length - l.replace(/^[\s·]+/, '').length;
		set.add(lead);
		const word = /^[\s·]*\S+/.exec(l);
		if (word) set.add(Math.min(l.length, lead + 1));
		for (const c of [...set].sort((a, b) => a - b)) ps.push([i, c]);
	});
	return ps;
}

const ids = args;
let todo;
if (textsFile) {
	const t = JSON.parse(readFileSync(textsFile, 'utf8'));
	todo = [...new Set(t.map((x) => x.id))].map((id) => ({ level: levels.find((l) => l.id === id), texts: t.filter((x) => x.id === id) }));
} else todo = pick(ids).map((level) => ({ level, texts: textsFor(level) }));

await page.goto(base + '?debug#/');
for (const { level, texts } of todo) {
	const t0 = Date.now();
	await page.goto(base + '?debug#/level/' + level.id);
	await page.waitForSelector('.cm-content', { timeout: 180000 });
	await page.waitForFunction(() => window.__lean?.running, null, { timeout: 180000 });
	const res = [];
	for (const { name, text } of texts) {
		await setText(text);
		const entry = { name, text, positions: [] };
		for (const [line, col] of positions(text)) {
			await moveTo(line, col);
			const u = await stableUi();
			entry.positions.push({ line, col, ui: u, lean: await leanGoals(text, line, col) });
		}
		res.push(entry);
	}
	writeFileSync(join(out, `${level.id}.json`), JSON.stringify(res, null, 1));
	console.log(`${level.id}: ${texts.length} texts, ${res.reduce((n, r) => n + r.positions.length, 0)} positions, ${((Date.now() - t0) / 1000).toFixed(0)} s`);
}
await b.close();
