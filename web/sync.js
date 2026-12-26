// Cloud backup: keeps a copy of the progress (proofs included) on the site's server under a private
// code, and merges it with this browser's copy, so progress survives the browser clearing its storage
// and can be continued on another device by entering the same code.
//
// The code is the only key: anyone who has it can read and change that progress.
//
// The first rating or note on a level turns the backup on by itself (a new code), unless the player
// turned it off in this browser: notes are meant to last.

import { progress, mergeProgress, migrate, on } from './store.js';

const KEY = 'infdesc:sync';
const PUSH_DELAY = 15_000; // after the last change
const SOLVED_DELAY = 1_500; // after a level is solved
const PULL_EVERY = 60_000; // on focus, at most this often

const read = () => {
	try {
		return JSON.parse(localStorage.getItem(KEY)) ?? {};
	} catch {
		return {};
	}
};
let state = read(); // { code, rev, syncedAt }
const write = () => {
	try {
		localStorage.setItem(KEY, JSON.stringify(state));
	} catch {}
};

const listeners = new Set();
let status = { busy: false, error: null };
const emit = () => listeners.forEach((fn) => fn(syncState()));
/** Calls fn({ code, syncedAt, busy, error }) whenever the sync state changes. */
export function onSync(fn) {
	listeners.add(fn);
	return () => listeners.delete(fn);
}
export const syncState = () => ({ code: state.code ?? null, syncedAt: state.syncedAt ?? null, ...status });

// 24 characters from 57 that are hard to confuse (no 0/O, 1/l/I): about 140 bits.
const ALPHABET = 'abcdefghijkmnopqrstuvwxyzABCDEFGHJKLMNPQRSTUVWXYZ23456789';
export function newCode() {
	const out = [];
	while (out.length < 24) {
		const [x] = crypto.getRandomValues(new Uint8Array(1));
		if (x < 256 - (256 % ALPHABET.length)) out.push(ALPHABET[x % ALPHABET.length]);
	}
	return out.join('');
}
export const validCode = (c) => /^[A-Za-z0-9_-]{24,64}$/.test(c);

const url = () => `/api/progress/${state.code}`;
const snapshot = () => ({ app: 'infdesc', ...progress });

let dirty = false;
let merging = false;
// A merge saves the progress too: that is not a change of this browser's to send.
function merge(data) {
	merging = true;
	try {
		mergeProgress(migrate(data), { quiet: true });
	} finally {
		merging = false;
	}
}
let timer = 0;
let running = null;

async function request(method, body, keepalive = false) {
	const res = await fetch(url(), {
		method,
		headers: body ? { 'content-type': 'application/json' } : {},
		body: body ? JSON.stringify(body) : undefined,
		keepalive,
		cache: 'no-store'
	});
	const data = await res.json().catch(() => ({}));
	return { status: res.status, data };
}

/** Pulls the cloud copy, merges it in, and pushes the result if it differs. */
export function syncNow() {
	if (!state.code) return Promise.resolve();
	running ??= (async () => {
		status = { busy: true, error: null };
		emit();
		try {
			const pulled = await request('GET');
			let rev = 0;
			if (pulled.status === 200) {
				rev = pulled.data.rev;
				merge(pulled.data.data);
			} else if (pulled.status !== 404) throw new Error(`server answered ${pulled.status}`);
			const remote = pulled.status === 200 ? JSON.stringify(migrate(pulled.data.data)) : null;
			if (dirty || remote !== JSON.stringify(migrate(snapshot()))) {
				for (let attempt = 0; attempt < 3; attempt++) {
					dirty = false;
					const put = await request('PUT', { rev, data: snapshot() });
					if (put.status === 200) {
						rev = put.data.rev;
						break;
					}
					if (put.status !== 409) throw new Error(`server answered ${put.status}`);
					// Another device wrote in between: merge its copy and try again.
					rev = put.data.rev;
					merge(put.data.data);
				}
			}
			state.rev = rev;
			state.syncedAt = Date.now();
			write();
			status = { busy: false, error: null };
		} catch (e) {
			dirty = true;
			status = { busy: false, error: navigator.onLine === false ? 'offline' : String(e.message ?? e) };
		} finally {
			running = null;
			emit();
		}
	})();
	return running;
}

function schedule(delay) {
	if (!state.code) return;
	clearTimeout(timer);
	timer = setTimeout(syncNow, delay);
}

/** Turns cloud backup on with `code` (a new one, or one from another device) and syncs. */
export async function enableSync(code) {
	state = { code, rev: 0, syncedAt: null };
	write();
	dirty = true;
	await syncNow();
	return syncState();
}

/** Stops syncing in this browser. The cloud copy stays, reachable with the code. */
export function disableSync() {
	clearTimeout(timer);
	state = { off: true };
	write();
	status = { busy: false, error: null };
	emit();
}

let started = false;
export function startSync() {
	if (started) return;
	started = true;
	on('saved', () => {
		if (merging) return;
		dirty = true;
		schedule(PUSH_DELAY);
	});
	on('solved', () => schedule(SOLVED_DELAY));
	on('notes', () => {
		if (!state.code && !state.off) enableSync(newCode());
		else schedule(SOLVED_DELAY);
	});
	// Leaving the page: send what has not been sent (keepalive requests are limited to 64 KB).
	addEventListener('visibilitychange', () => {
		if (!state.code) return;
		if (document.visibilityState === 'hidden' && dirty && !running) {
			const body = JSON.stringify({ rev: state.rev ?? 0, data: snapshot() });
			if (body.length < 60_000) {
				dirty = false;
				request('PUT', JSON.parse(body), true)
					.then((r) => {
						if (r.status === 200) ((state.rev = r.data.rev), (state.syncedAt = Date.now()), write());
						else dirty = true;
					})
					.catch(() => (dirty = true));
			}
		} else if (document.visibilityState === 'visible' && Date.now() - (state.syncedAt ?? 0) > PULL_EVERY) syncNow();
	});
	addEventListener('online', () => dirty && syncNow());
	if (state.code) syncNow();
}
