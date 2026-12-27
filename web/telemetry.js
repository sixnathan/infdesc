// How the game is played, sent anonymously to the site (POST /api/events, table `events`; read with
// tools/telemetry.mjs). Under the same setting and random player id as the proofs (web/collect.js).
//
// Events (kind, level, data):
//   session   once per page load: browser, OS, screen, theme, language, page timings, levels solved
//   view      a page left (home, map, world, gym, lesson, notes; levels are `visit`s), with the
//             active time spent on it; `hidden` when the tab was hidden instead (the time so far)
//   visit     a stay on a level, sent when the player leaves it (or hides the tab): active time,
//             edits, checks, checks with errors, the most common first errors, hints, solved
//   solved    a level solved: active time over all visits until then, visits, checks, hints
//   check     each new text checked: the whole proof (or code or answers), the verdict, every message
//             with its line, and the active time into the visit
//   hint      a hint revealed: its number at that step and how many the step has, its text, the
//             whole proof (or code) then, the cursor line and column or typewriter step, and the
//             line of the step it belongs to
//   lean      Lean started (time and bytes downloaded), restarted (reason), failed or unsupported
//   leanlog   a worrying line from the Lean worker (thread pool exhausted, stack overflow, ...)
//   error     an uncaught error or rejected promise in the page (message and where), once each
//   setting   a setting changed (not text settings)
// "Active" time counts only while the tab is visible and the player has used the mouse or the
// keyboard in the last minute.
import { settings, progress, on } from './store.js';
import { onStatus } from './lean.js';
import { parseRoute } from './router.js';
import { player, PREFIX } from './collect.js';

const FLUSH_EVERY = 10_000;
const MAX_BATCH = 100;
const MAX_SESSION = 3000; // events sent per page load at most
const IDLE = 60_000;
const TICK = 5_000;
const TOTALS_KEY = `${PREFIX}:level-totals`; // id -> { ms, visits, checks, hints } until solved

const session = [...crypto.getRandomValues(new Uint8Array(9))].map((b) => b.toString(36).padStart(2, '0')).join('').slice(0, 16);
let queue = [];
let sentCount = 0;
let started = false;

export function track(kind, level = null, data = {}) {
	if (!started || !settings.shareProofs || sentCount + queue.length >= MAX_SESSION) return;
	queue.push({ at: Date.now(), kind, level, data });
	if (queue.length >= MAX_BATCH) flush();
}

function flush(keepalive = false) {
	if (!queue.length) return;
	if (!settings.shareProofs) return void (queue = []);
	while (queue.length) {
		// keepalive requests are limited to 64 KB in all: keep each batch well under that.
		let batch = queue.splice(0, MAX_BATCH);
		while (batch.length > 1 && JSON.stringify(batch).length > 48_000) queue.unshift(batch.pop());
		sentCount += batch.length;
		const body = JSON.stringify({ player: player(), session, events: batch });
		fetch('/api/events', { method: 'POST', headers: { 'content-type': 'application/json' }, body, keepalive }).catch(() => {});
	}
}

// ---- active time --------------------------------------------------------------------------------
let lastInput = Date.now();
let activeMs = 0; // on the current page or level visit
const visible = () => document.visibilityState === 'visible';
function tick() {
	if (visible() && Date.now() - lastInput < IDLE) activeMs += TICK;
}
const takeActive = () => {
	const ms = activeMs;
	activeMs = 0;
	return ms;
};

// ---- level visits --------------------------------------------------------------------------------
let visit = null; // { id, at, edits, checks, errorChecks, errors: Map(message -> n), hints, solved, checkMs }
const readTotals = () => {
	try {
		return JSON.parse(localStorage.getItem(TOTALS_KEY)) ?? {};
	} catch {
		return {};
	}
};
function addTotals(id, add) {
	const all = readTotals();
	const e = (all[id] ??= { ms: 0, visits: 0, checks: 0, hints: 0 });
	for (const [k, v] of Object.entries(add)) e[k] = (e[k] ?? 0) + v;
	try {
		localStorage.setItem(TOTALS_KEY, JSON.stringify(all));
	} catch {}
	return e;
}

function openVisit(id) {
	takeActive();
	visit = { id, checkEvents: 0, lastProof: null, lastVerdict: null, edits: 0, checks: 0, errorChecks: 0, errors: new Map(), hints: 0, solved: false, wasSolved: !!progress.levels[id]?.solved, checkMs: 0 };
}
function closeVisit() {
	if (!visit) return;
	const v = visit;
	visit = null;
	const ms = takeActive();
	if (!v.wasSolved && !v.solved) addTotals(v.id, { ms, visits: 1, checks: v.checks, hints: v.hints });
	const errors = [...v.errors].sort((a, b) => b[1] - a[1]).slice(0, 5);
	track('visit', v.id, { ms, edits: v.edits, checks: v.checks, errorChecks: v.errorChecks, errors, hints: v.hints, solved: v.solved, before: v.wasSolved, checkMs: v.checkMs });
}

// Called by the level page after each check (views/level.js onVerdict). `detail`: { proof, messages:
// [{ line, col, severity, message }] }; a `check` event keeps each new text with its messages, so a
// level's proof can be replayed as it was written.
const MAX_CHECKS = 300; // check events per visit at most
export function noteCheck(id, verdict, errors, firstError, detail = null) {
	if (visit?.id !== id) return;
	if (detail?.proof != null) {
		const proof = String(detail.proof).slice(0, 16_000);
		if (proof === visit.lastProof && verdict === visit.lastVerdict) return; // the same check reported again
		visit.lastProof = proof;
		visit.lastVerdict = verdict;
		if (visit.checkEvents++ < MAX_CHECKS)
			track('check', id, {
				verdict,
				errors,
				proof,
				messages: (detail.messages ?? []).slice(0, 20).map((m) => ({ ...m, message: String(m.message ?? '').slice(0, 400) })),
				ms: activeMs
			});
	}
	visit.checks++;
	if (errors) {
		visit.errorChecks++;
		const m = String(firstError ?? '').split('\n')[0].slice(0, 160);
		if (m) visit.errors.set(m, (visit.errors.get(m) ?? 0) + 1);
	}
}

// Called when the player reveals a hint: n is its number at that step, of `of`; `where` is the
// whole proof or code at that moment, the cursor (line, col; 1-based) or typewriter step, the line
// of the step the hint is for (stepLine), and the hint's text.
export function noteHint(id, n, of, where = {}) {
	if (visit?.id === id) visit.hints++;
	const proof = typeof where.proof === 'string' ? where.proof.slice(0, 16_000) : undefined;
	track('hint', id, { n, of, ...where, proof });
}

function onSolved(id) {
	if (visit?.id !== id || visit.solved || visit.wasSolved) return;
	visit.solved = true;
	const before = readTotals()[id] ?? { ms: 0, visits: 0, checks: 0, hints: 0 };
	const ms = before.ms + activeMs;
	track('solved', id, { ms, visits: before.visits + 1, checks: before.checks + visit.checks, hints: before.hints + visit.hints, edits: visit.edits });
	const all = readTotals();
	delete all[id];
	try {
		localStorage.setItem(TOTALS_KEY, JSON.stringify(all));
	} catch {}
}

// ---- pages --------------------------------------------------------------------------------------
let page = null; // { name, id }
function onRoute() {
	const r = parseRoute();
	if (page && !(page.name === 'level' && r.name === 'level' && page.id === r.id)) {
		if (page.name === 'level') closeVisit();
		else track('view', null, { page: page.name, id: page.id ?? null, ms: takeActive() });
	}
	if (!page || page.name !== r.name || page.id !== r.id) {
		page = { name: r.name, id: r.id ?? null };
		if (r.name === 'level') openVisit(r.id);
		else takeActive();
	}
	flush();
}

// ---- Lean ----------------------------------------------------------------------------------------
function watchLean() {
	let phase = null;
	let since = 0;
	let total = 0;
	let checkingSince = 0;
	onStatus((s) => {
		if (s.checking && !checkingSince) checkingSince = performance.now();
		if (!s.checking && checkingSince) {
			if (visit) visit.checkMs = Math.max(visit.checkMs, Math.round(performance.now() - checkingSince));
			checkingSince = 0;
		}
		if (s.phase === phase) {
			if (s.total) total = s.total;
			return;
		}
		const was = phase;
		phase = s.phase;
		if (s.phase === 'download' || (s.phase === 'restarting' && !since)) since = performance.now();
		if (s.total) total = s.total;
		if (s.phase === 'ready' && since) {
			track('lean', null, { event: was === 'restarting' ? 'restarted' : 'ready', ms: Math.round(performance.now() - since), bytes: total, version: s.version ?? null });
			since = 0;
		} else if (s.phase === 'restarting') track('lean', null, { event: 'restart', reason: String(s.reason ?? '').slice(0, 200) });
		else if (s.phase === 'error') track('lean', null, { event: 'error', error: String(s.error ?? '').slice(0, 300) });
		else if (s.phase === 'unsupported') track('lean', null, { event: 'unsupported', error: String(s.error ?? '').slice(0, 300) });
	});
}

const WORRYING = /exhausted|RangeError|unreachable|out of bounds|abort|stack|memory|watchdog|crash/i;
const seenLogs = new Set();
// Called with each line the Lean worker logs (web/lean.js onLog).
export function noteLeanLog(line) {
	const s = String(line).slice(0, 300);
	if (!WORRYING.test(s) || seenLogs.has(s) || seenLogs.size > 50) return;
	seenLogs.add(s);
	track('leanlog', page?.name === 'level' ? page.id : null, { line: s });
}

// ---- errors in the page -------------------------------------------------------------------------
const seenErrors = new Set();
function onError(message, where, stack) {
	const key = `${message}\n${where}`;
	if (seenErrors.has(key) || seenErrors.size > 30) return;
	seenErrors.add(key);
	track('error', page?.name === 'level' ? page.id : null, {
		message: String(message).slice(0, 300),
		where: String(where ?? '').replace(location.origin, '').slice(0, 200),
		stack: String(stack ?? '').split('\n').slice(0, 6).join('\n').replaceAll(location.origin, '').slice(0, 1200),
		page: page?.name ?? null
	});
}

// ---- the session --------------------------------------------------------------------------------
function browser() {
	const ua = navigator.userAgent;
	const m = ua.match(/(Edg|OPR|Firefox|FxiOS|CriOS|Chrome|Version)\/(\d+)/);
	const name = !m ? 'other' : { Edg: 'Edge', OPR: 'Opera', FxiOS: 'Firefox', CriOS: 'Chrome', Version: /Safari/.test(ua) ? 'Safari' : 'other' }[m[1]] ?? m[1];
	const os = /iPhone|iPad|iPod/.test(ua) || (/Macintosh/.test(ua) && navigator.maxTouchPoints > 1) ? 'iOS' : /Android/.test(ua) ? 'Android' : /Mac OS X/.test(ua) ? 'macOS' : /Windows/.test(ua) ? 'Windows' : /CrOS/.test(ua) ? 'ChromeOS' : /Linux/.test(ua) ? 'Linux' : 'other';
	return { browser: name, major: m ? Number(m[2]) : null, os };
}

function sessionData() {
	const nav = performance.getEntriesByType?.('navigation')?.[0];
	const levels = Object.values(progress.levels ?? {});
	return {
		...browser(),
		mobile: matchMedia('(pointer: coarse)').matches,
		screen: [screen.width, screen.height],
		window: [innerWidth, innerHeight],
		dpr: devicePixelRatio,
		cores: navigator.hardwareConcurrency ?? null,
		memory: navigator.deviceMemory ?? null,
		lang: navigator.language,
		tz: Intl.DateTimeFormat().resolvedOptions().timeZone ?? null,
		theme: settings.theme ?? null,
		dark: matchMedia('(prefers-color-scheme: dark)').matches,
		isolated: globalThis.crossOriginIsolated === true,
		referrer: document.referrer && !document.referrer.startsWith(location.origin) ? new URL(document.referrer).host : null,
		page: parseRoute().name,
		load: nav ? { response: Math.round(nav.responseEnd), interactive: Math.round(nav.domInteractive), type: nav.type } : null,
		started: Math.round(performance.now()), // when the game data was in and the page drawn
		solved: levels.filter((e) => e.solved).length,
		touched: levels.length,
		backup: (() => {
			try {
				return !!JSON.parse(localStorage.getItem(`${PREFIX}:sync`))?.code;
			} catch {
				return false;
			}
		})(),
		build: document.querySelector('script[src*="app-"]')?.getAttribute('src')?.match(/app-([^./]+)/)?.[1] ?? null
	};
}

export function startTelemetry() {
	if (started) return;
	started = true;
	addEventListener('error', (e) => onError(e.message, `${e.filename ?? ''}:${e.lineno ?? ''}:${e.colno ?? ''}`, e.error?.stack));
	addEventListener('unhandledrejection', (e) => onError(e.reason?.message ?? String(e.reason), 'promise', e.reason?.stack));
	for (const type of ['pointerdown', 'keydown', 'wheel', 'touchstart']) addEventListener(type, () => (lastInput = Date.now()), { passive: true, capture: true });
	addEventListener('pointermove', () => (lastInput = Date.now()), { passive: true });
	track('session', null, sessionData());
	setInterval(tick, TICK);
	setInterval(() => flush(), FLUSH_EVERY);
	on('proof', ({ id }) => visit?.id === id && visit.edits++);
	on('solved', ({ id }) => onSolved(id));
	on('settings', ({ name, value }) => typeof value !== 'string' || value.length <= 20 ? track('setting', null, { name, value }) : null);
	watchLean();
	addEventListener('hashchange', onRoute);
	onRoute();
	// Leaving or hiding the page ends the level visit (a new one starts when the page is back).
	let hidden = false; // pagehide and visibilitychange both come when a tab closes
	const hide = () => {
		if (hidden) return flush(true);
		hidden = true;
		if (page?.name === 'level') closeVisit();
		else if (page) track('view', null, { page: page.name, id: page.id ?? null, ms: takeActive(), hidden: true });
		flush(true);
	};
	addEventListener('pagehide', hide);
	document.addEventListener('visibilitychange', () => {
		if (!visible()) return hide();
		hidden = false;
		if (page?.name === 'level' && !visit) {
			lastInput = Date.now();
			openVisit(page.id);
		}
	});
}
