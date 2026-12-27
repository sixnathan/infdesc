// Sends the proofs players write to the site (POST /api/proofs, stored in D1; read with
// tools/proofs.mjs): every solved proof, and the unfinished text of a level when the player has
// stopped editing it for a while or leaves the page; and the player's ratings and notes on levels
// (POST /api/notes, read with tools/notes.mjs), a few seconds after they change. Anonymous: the only id is a random one made
// here. Off when settings.shareProofs is off; a one-line notice says so on the first visit.
import { h } from './dom.js';
import { t } from './i18n.js';
import { settings, setSetting, levelProgress, progress, on } from './store.js';
import { game } from './game.js';

export const PREFIX = 'infdesc';
const PLAYER_KEY = `${PREFIX}:player`;
const NOTICE_KEY = 'infdesc:proofs-notice';
const IDLE = 60_000; // an attempt is sent after this long without edits

export function player() {
	let id = localStorage.getItem(PLAYER_KEY);
	if (!id) {
		const bytes = crypto.getRandomValues(new Uint8Array(16));
		id = [...bytes].map((b) => b.toString(36).padStart(2, '0')).join('').slice(0, 24);
		localStorage.setItem(PLAYER_KEY, id);
	}
	return id;
}

const sent = new Set(); // level + kind + text already sent from this page
function send(level, kind, proof, keepalive = false) {
	if (!settings.shareProofs || !proof?.trim() || !game?.levels?.has(level)) return;
	const key = `${level}\n${kind}\n${proof}`;
	if (sent.has(key)) return;
	sent.add(key);
	const body = JSON.stringify({ player: player(), level, kind, proof });
	fetch('/api/proofs', { method: 'POST', headers: { 'content-type': 'application/json' }, body, keepalive }).catch(() => sent.delete(key));
}

// Ratings and notes: the latest of each level, a few seconds after a change. Those changed since the
// last send (NOTES_KEY, a time) also go on startup, so notes made before this existed are sent too.
const NOTES_KEY = 'infdesc:notes-sent';
const notesPending = new Map(); // level -> timer
function sendNotes(level, keepalive = false) {
	clearTimeout(notesPending.get(level));
	notesPending.delete(level);
	const e = levelProgress(level);
	if (!settings.shareProofs || !e || !game?.levels?.has(level)) return;
	const body = JSON.stringify({ player: player(), level, rating: e.rating ?? null, notes: e.notes ?? '' });
	fetch('/api/notes', { method: 'POST', headers: { 'content-type': 'application/json' }, body, keepalive })
		.then((r) => r.ok && localStorage.setItem(NOTES_KEY, String(Math.max(Number(localStorage.getItem(NOTES_KEY)) || 0, e.notesAt ?? 0, e.ratingAt ?? 0))))
		.catch(() => {});
}
function sendOldNotes() {
	const since = Number(localStorage.getItem(NOTES_KEY)) || 0;
	for (const [id, e] of Object.entries(progress.levels)) if (Math.max(e.notesAt ?? 0, e.ratingAt ?? 0) > since && (e.rating || e.notes?.trim())) sendNotes(id);
}

const pending = new Map(); // level -> timer
function flush(keepalive = false) {
	for (const [level, timer] of pending) {
		clearTimeout(timer);
		const e = levelProgress(level);
		if (!e?.solved || e.proof !== e.solvedProof) send(level, 'attempt', e?.proof, keepalive);
	}
	pending.clear();
	for (const level of [...notesPending.keys()]) sendNotes(level, keepalive);
}

export function startCollecting() {
	on('proof', ({ id }) => {
		clearTimeout(pending.get(id));
		pending.set(
			id,
			setTimeout(() => {
				pending.delete(id);
				const e = levelProgress(id);
				if (!e?.solved || e.proof !== e.solvedProof) send(id, 'attempt', e?.proof);
			}, IDLE)
		);
	});
	on('solved', ({ id }) => {
		clearTimeout(pending.get(id));
		pending.delete(id);
		const e = levelProgress(id);
		send(id, 'solved', e?.solvedProof ?? e?.proof);
	});
	on('notes', ({ id }) => {
		clearTimeout(notesPending.get(id));
		notesPending.set(id, setTimeout(() => sendNotes(id), 4000));
	});
	if (settings.shareProofs) sendOldNotes();
	addEventListener('hashchange', () => flush());
	addEventListener('pagehide', () => flush(true));
	document.addEventListener('visibilitychange', () => document.visibilityState === 'hidden' && flush(true));
	if (settings.shareProofs && !localStorage.getItem(NOTICE_KEY)) showNotice();
}

function showNotice() {
	const close = () => {
		localStorage.setItem(NOTICE_KEY, '1');
		bar.remove();
	};
	const bar = h(
		'div.proofs-notice',
		{ role: 'status' },
		h('span', t('proofs.notice')),
		h('button.btn.btn-sm', { type: 'button', on: { click: close } }, t('proofs.ok')),
		h('button.btn.btn-sm', { type: 'button', on: { click: () => (setSetting('shareProofs', false), close()) } }, t('proofs.off'))
	);
	document.body.append(bar);
}
