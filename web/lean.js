// The one Lean process of the page (runtime/lean-service.js), plus a small status store the
// interface renders (header pill, loading overlays). Lean boots as soon as the game data is in,
// with the imports of the world the player will most likely open, so opening that level costs
// nothing extra.
import { LeanServer, makeHeader, importsOf } from '../runtime/lean-service.js';
import { noteLeanLog } from './telemetry.js';

const listeners = new Set();
export const status = { phase: 'idle', got: 0, total: 0, label: '', error: null, version: null, checking: false };

function set(patch) {
	Object.assign(status, patch);
	for (const fn of listeners) fn(status);
}
export function onStatus(fn) {
	listeners.add(fn);
	fn(status);
	return () => listeners.delete(fn);
}

export function unsupported() {
	const missing = [];
	if (!globalThis.crossOriginIsolated) missing.push('cross-origin isolation');
	if (typeof SharedArrayBuffer === 'undefined') missing.push('SharedArrayBuffer');
	if (typeof DecompressionStream === 'undefined') missing.push('DecompressionStream');
	try {
		if (!WebAssembly.validate(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 1, 4, 1, 96, 0, 0, 3, 2, 1, 0, 10, 8, 1, 6, 0, 6, 64, 25, 11, 11])))
			missing.push('WebAssembly exceptions');
	} catch {
		missing.push('WebAssembly');
	}
	return missing;
}

let server = null;
let failed = null;

export function getLean() {
	if (server || failed) return server;
	const missing = unsupported();
	if (missing.length) {
		failed = missing;
		set({ phase: 'unsupported', error: missing.join(', ') });
		return null;
	}
	try {
		server = new LeanServer({
			onProgress(got, total, label) {
				if (got < total) set({ phase: status.phase === 'ready' || status.phase === 'restarting' ? 'restarting' : 'download', got, total, label });
				else set({ phase: 'starting', got, total, label });
			},
			onReady({ lean }) {
				set({ phase: 'ready', version: lean, error: null });
			},
			onRestart(reason) {
				set({ phase: 'restarting', got: 0, total: 0, reason });
			},
			onProcessing(ranges, version, done) {
				if (version === server.version) set({ checking: !done });
			},
			onError(error) {
				set({ phase: 'error', error: error.message });
			},
			onLog: (line) => (console.debug('[lean]', line), noteLeanLog(line))
		});
	} catch (e) {
		failed = [e.message];
		set({ phase: 'error', error: e.message });
		return null;
	}
	if (new URLSearchParams(location.search).has('debug')) window.__lean = server;
	return server;
}

/** Starts Lean in the background with `imports` (no document yet). */
export function bootLean(imports) {
	const s = getLean();
	if (!s || s.state !== 'idle') return;
	if (status.phase === 'idle') set({ phase: 'download' });
	s.boot(imports).catch(() => {});
}

/** Retry after a failed start. */
export function retryLean() {
	if (!server) return;
	set({ phase: 'download', error: null });
	server.start().catch(() => {});
}

/** True if a document with `imports` needs a different Lean process than the running one. */
export function needsRestart(imports) {
	if (!server?.text) return false;
	return importsOf(server.text).join('\n') !== importsOf(makeHeader(imports)).join('\n');
}

/**
 * Replaces the document and resolves with { version, diagnostics, current } once Lean has checked
 * it. `current` is false if a newer document replaced this one meanwhile (ignore the result).
 */
export async function check(text) {
	const s = getLean();
	if (!s) throw new Error('Lean is not available');
	const v = s.setDocument(text);
	const r = await s.processed(v);
	return { version: r.version, diagnostics: r.diagnostics, current: s.text === text && r.version >= v };
}

/** An edit while typing; returns the version the text will get. */
export function edit(text) {
	return getLean()?.change(text);
}

export const processed = (v) => getLean()?.processed(v);

export async function goalsAt(pos) {
	const s = getLean();
	if (!s?.running) return null;
	try {
		return await s.goals(pos.line, pos.character);
	} catch {
		return null;
	}
}

export async function hoverAt(pos) {
	const s = getLean();
	if (!s?.running) return null;
	try {
		return await s.hover(pos.line, pos.character);
	} catch {
		return null;
	}
}

/** { missingBytes, bytes } of the library packs `imports` need, or null if unknown. */
export async function packInfo(imports) {
	try {
		return await getLean()?.packStatus(imports);
	} catch {
		return null;
	}
}

let prefetching = null;
/** Warms the pack cache for `imports` in idle time (next world's libraries). */
export function prefetch(imports) {
	const key = imports.join(',');
	if (!server || prefetching === key) return;
	prefetching = key;
	server.prefetch(imports).catch(() => {});
}

export const leanText = () => server?.text;

/** The diagnostics Lean has sent so far for document version v. */
export const diagnosticsFor = (v) => getLean()?.result(v)?.diagnostics ?? [];

/** Calls fn(diagnostics, version) for every diagnostics report; returns whether it is hooked. */
export function onDiagnostics(fn) {
	const s = getLean();
	if (!s) return false;
	s.addEventListener('diagnostics', (e) => fn(e.detail[0], e.detail[1]));
	return true;
}
export const leanVersion = () => server?.version ?? 0;
