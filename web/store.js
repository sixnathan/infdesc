// Settings and progress, kept in localStorage.
//
// Progress is keyed by stable level ids, so content updates never lose it:
//   { schema: 2, levels: { [levelId]: { proof, solved, hash, solvedAt, updatedAt, help, reveal,
//                                       solvedProof, history: [{ proof, at }], notes, notesAt,
//                                       rating, ratingAt } },  (rating: the player's 1–10 difficulty)
//     worlds: { [worldId]: { readIntro } }, last: levelId }
// `hash` is the level's content hash the proof was solved against. When the game's hash for that
// level differs, the level "needs re-check": it still counts as solved for unlocking, and the
// proof is checked again the next time the level is opened.

const SETTINGS_KEY = 'infdesc:settings';
const PROGRESS_KEY = 'infdesc:progress';
export const SCHEMA = 2;

const DEFAULT_SETTINGS = {
	theme: 'system', // light | dark | system
	mode: 'editor', // editor | typewriter
	fontSize: 14,
	vim: false,
	rules: 'regular', // regular | relaxed
	reduceMotion: false,
	showLocked: false, // inventory: show locked items
	gymTitles: false, // gym: show titles and topics before a problem is solved
	gymAnyOrder: false, // gym: open problems before the story levels they need
	shareProofs: true, // send proofs, anonymously, to the site (web/collect.js)
	layout: null // panel widths, set by dragging
};

const parse = (s) => {
	try {
		return JSON.parse(s);
	} catch {
		return null;
	}
};

function read(key) {
	try {
		return parse(localStorage.getItem(key));
	} catch {
		return null;
	}
}
function write(key, value) {
	try {
		localStorage.setItem(key, JSON.stringify(value));
	} catch (e) {
		console.warn('could not save', key, e);
	}
}

// ---- events ----------------------------------------------------------------------------------
const listeners = new Map();
export function on(event, fn) {
	if (!listeners.has(event)) listeners.set(event, new Set());
	listeners.get(event).add(fn);
	return () => listeners.get(event).delete(fn);
}
function emit(event, detail) {
	for (const fn of listeners.get(event) ?? []) fn(detail);
}

// ---- settings --------------------------------------------------------------------------------
export const settings = { ...DEFAULT_SETTINGS, ...(read(SETTINGS_KEY) ?? {}) };
if (settings.rules !== 'relaxed') settings.rules = 'regular';

export function setSetting(name, value) {
	if (settings[name] === value) return;
	settings[name] = value;
	write(SETTINGS_KEY, settings);
	emit('settings', { name, value });
}

const darkQuery = globalThis.matchMedia?.('(prefers-color-scheme: dark)');
const motionQuery = globalThis.matchMedia?.('(prefers-reduced-motion: reduce)');
export function applyAppearance() {
	const root = document.documentElement;
	const dark = settings.theme === 'dark' || (settings.theme === 'system' && darkQuery?.matches);
	root.classList.toggle('dark', !!dark);
	root.classList.toggle('reduce-motion', !!(settings.reduceMotion || motionQuery?.matches));
	root.style.setProperty('--code-size', `${settings.fontSize}px`);
	document.querySelector('meta[name=theme-color]')?.setAttribute('content', dark ? '#15191b' : '#f8f4ea');
}
darkQuery?.addEventListener('change', applyAppearance);
motionQuery?.addEventListener('change', applyAppearance);
on('settings', ({ name }) => {
	if (name === 'theme' || name === 'fontSize' || name === 'reduceMotion') applyAppearance();
});

// ---- progress --------------------------------------------------------------------------------
const emptyProgress = () => ({ schema: SCHEMA, levels: {}, worlds: {}, last: null, unlocked: [] });

/**
 * Brings stored progress of any earlier schema up to the current one. Unknown shapes give empty
 * progress rather than an exception.
 */
export function migrate(raw) {
	if (!raw || typeof raw !== 'object') return emptyProgress();
	let p = raw;
	// Schema 1 (pre-release): { version: 1, data: { [levelId]: { code, completed } } }.
	if (!p.schema && p.data && typeof p.data === 'object') {
		const levels = {};
		for (const [id, v] of Object.entries(p.data)) {
			if (!v || typeof v !== 'object') continue;
			levels[id] = { proof: String(v.code ?? v.proof ?? ''), solved: !!v.completed, hash: v.hash ?? null };
		}
		p = { schema: 2, levels, worlds: {}, last: null };
	}
	if (p.schema > SCHEMA) console.warn('progress from a newer version of the game; keeping what is understood');
	const out = emptyProgress();
	for (const [id, v] of Object.entries(p.levels ?? {})) {
		if (!v || typeof v !== 'object') continue;
		out.levels[id] = {
			proof: typeof v.proof === 'string' ? v.proof : '',
			solved: !!v.solved,
			hash: typeof v.hash === 'string' ? v.hash : null,
			solvedAt: v.solvedAt ?? null,
			updatedAt: v.updatedAt ?? null,
			help: Number.isInteger(v.help) ? v.help : 0,
			reveal: cleanReveal(v.reveal),
			solvedProof: typeof v.solvedProof === 'string' ? v.solvedProof : v.solved && typeof v.proof === 'string' && v.proof ? v.proof : null,
			history: cleanHistory(v.history),
			notes: typeof v.notes === 'string' ? v.notes : '',
			notesAt: Number.isFinite(v.notesAt) ? v.notesAt : null,
			formed: typeof v.formed === 'string' ? v.formed : undefined,
			rating: Number.isInteger(v.rating) && v.rating >= 1 && v.rating <= 10 ? v.rating : null,
			ratingAt: Number.isFinite(v.ratingAt) ? v.ratingAt : null
		};
	}
	for (const [id, v] of Object.entries(p.worlds ?? {})) if (v && typeof v === 'object') out.worlds[id] = { readIntro: !!v.readIntro, goAhead: !!v.goAhead };
	out.last = typeof p.last === 'string' ? p.last : null;
	out.unlocked = Array.isArray(p.unlocked) ? p.unlocked.filter((x) => typeof x === 'string') : [];
	return out;
}

export const progress = migrate(read(PROGRESS_KEY));

let saveTimer;
function save(now = false) {
	clearTimeout(saveTimer);
	if (now) write(PROGRESS_KEY, progress);
	else saveTimer = setTimeout(() => write(PROGRESS_KEY, progress), 300);
	emit('saved');
}
globalThis.addEventListener?.('pagehide', () => save(true));

export const levelProgress = (id) => progress.levels[id];

function entry(id) {
	return (progress.levels[id] ??= { proof: '', solved: false, hash: null, solvedAt: null, updatedAt: null, help: 0, reveal: {}, solvedProof: null, history: [], notes: '', notesAt: null, rating: null, ratingAt: null });
}

// Earlier versions of a level's proof, newest first: one is kept each time the proof changes after a
// pause of SNAPSHOT_MS, and before it is emptied (Reset) or replaced (Restore).
const HISTORY_MAX = 12;
const merged = new Map(); // level -> the proof text mergeProgress replaced (until the next save)
/** The proof text a merge (cloud or file) replaced for this level, if it hasn't been edited since. */
export const replacedByMerge = (id) => merged.get(id);
const SNAPSHOT_MS = 3 * 60 * 1000;

function cleanHistory(list) {
	if (!Array.isArray(list)) return [];
	return list.filter((x) => x && typeof x.proof === 'string' && x.proof.trim() && Number.isFinite(x.at)).slice(0, HISTORY_MAX).map((x) => ({ proof: x.proof, at: x.at }));
}

function remember(e, proof, at) {
	if (!proof.trim()) return;
	e.history ??= [];
	if (e.history.some((x) => x.proof === proof)) return;
	e.history.unshift({ proof, at: at ?? Date.now() });
	e.history.length = Math.min(e.history.length, HISTORY_MAX);
}

export function saveProof(id, proof) {
	const e = entry(id);
	if (e.proof === proof) return;
	const now = Date.now();
	// The text as it was before this burst of editing (or before it is cleared) goes into the history.
	// So does a text that came from another device (an open editor would otherwise overwrite it).
	const fromMerge = merged.delete(id);
	if (e.proof && (!proof.trim() || now - (e.updatedAt ?? 0) > SNAPSHOT_MS || fromMerge)) remember(e, e.proof, e.updatedAt);
	e.proof = proof;
	e.updatedAt = now;
	save();
	emit('proof', { id, proof });
}

/**
 * A level whose assumptions moved into its goal (tools/goal-form.mjs): a proof saved against the
 * old statement starts by introducing them, with `line` (`intro hs x h`), so it still works.
 */
export function introduceSavedProofs(id, line) {
	const e = progress.levels[id];
	if (!e || !line || e.formed === line) return false;
	const fix = (p) => (p && p.trim() && !/^\s*intro\b/.test(p) ? `${line}\n${p}` : p);
	Object.assign(e, { proof: fix(e.proof), solvedProof: fix(e.solvedProof), formed: line });
	save(true);
	return true;
}

/** The player's own notes on a level (plain text). */
export function setNotes(id, text) {
	const e = entry(id);
	if ((e.notes ?? '') === text) return;
	e.notes = text;
	e.notesAt = Date.now();
	save();
	emit('notes', { id });
}

/** The player's own difficulty rating of a level, 1–10, or null to clear it. */
export function setRating(id, n) {
	const e = entry(id);
	if ((e.rating ?? null) === n) return;
	e.rating = n;
	e.ratingAt = Date.now();
	save();
	emit('notes', { id });
}

/** Replaces the level's proof with an earlier version, keeping the current one in the history. */
export function restoreProof(id, proof) {
	const e = entry(id);
	if (e.proof === proof) return;
	remember(e, e.proof, e.updatedAt);
	e.proof = proof;
	e.updatedAt = Date.now();
	save(true);
}

export function markSolved(id, hash) {
	const e = entry(id);
	const was = e.solved && e.hash === hash;
	e.solved = true;
	e.hash = hash ?? null;
	e.solvedAt ??= Date.now();
	if (e.proof.trim() && e.solvedProof !== e.proof) {
		if (e.solvedProof) remember(e, e.solvedProof, e.solvedAt);
		e.solvedProof = e.proof;
	}
	save(true);
	emit('solved', { id });
	if (!was) emit('progress', { id, solved: true });
}

/** A re-check found that the stored proof no longer solves the (changed) level. */
export function markUnsolved(id) {
	const e = entry(id);
	if (!e.solved) return;
	e.solved = false;
	e.hash = null;
	save(true);
	emit('progress', { id, solved: false });
}

export function setHelp(id, n) {
	entry(id).help = n;
	save();
}

/** How many hints the player has asked for at one proof step (keyed by that step's first hint). */
export function hintsRevealed(id, key) {
	return progress.levels[id]?.reveal?.[key] ?? 0;
}

export function revealHint(id, key, n) {
	(entry(id).reveal ??= {})[key] = n;
	save();
}

function cleanReveal(r) {
	const out = {};
	if (r && typeof r === 'object') for (const [k, n] of Object.entries(r)) if (Number.isInteger(n) && n > 0) out[k] = n;
	return out;
}

export function setLast(id) {
	if (progress.last === id) return;
	progress.last = id;
	save();
}

export function setWorldRead(id) {
	(progress.worlds[id] ??= { readIntro: false }).readIntro = true;
	save();
}

/** The player chose to play a world before finishing its prerequisites: do not ask again. */
export function setWorldGoAhead(id) {
	(progress.worlds[id] ??= { readIntro: false }).goAhead = true;
	save();
}

/** Relaxed rules: the player unlocks an inventory item by hand ("kind:name"). */
export function unlockItem(kind, name) {
	const key = `${kind}:${name}`;
	if (progress.unlocked.includes(key)) return;
	progress.unlocked.push(key);
	save(true);
	emit('progress', { unlocked: key });
}
export const isUnlockedByHand = (kind, name) => progress.unlocked.includes(`${kind}:${name}`);

export function eraseProgress() {
	const fresh = emptyProgress();
	for (const k of Object.keys(progress)) delete progress[k];
	Object.assign(progress, fresh);
	save(true);
	emit('progress', { erased: true });
}

export function exportProgress(gameHash) {
	return JSON.stringify({ app: 'infdesc', exported: new Date().toISOString(), game: gameHash ?? null, ...progress }, null, 2);
}

/** Parses an exported file; returns migrated progress or throws. */
export function parseImport(text) {
	const raw = parse(text);
	if (!raw || typeof raw !== 'object' || (raw.app !== 'infdesc' && !raw.schema && !raw.data)) throw new Error('not a progress file');
	return migrate(raw);
}

/**
 * Merges progress from a file or the cloud into this browser's: solved stays solved, the newer proof
 * text wins (the other goes into the history), histories are combined. Returns the number of levels
 * in `incoming`. With { quiet }, no 'progress' event unless something visible changed.
 */
export function mergeProgress(incoming, { quiet = false } = {}) {
	let n = 0;
	let changed = false;
	const before = JSON.stringify(progress);
	for (const [id, v] of Object.entries(incoming.levels)) {
		const e = entry(id);
		n++;
		if (v.solved && !e.solved) {
			e.solved = true;
			e.hash = v.hash;
			e.solvedAt = v.solvedAt ?? e.solvedAt;
			changed = true;
		} else if (v.solved && e.solved && !e.hash && v.hash) e.hash = v.hash;
		if (v.solvedProof && !e.solvedProof) e.solvedProof = v.solvedProof;
		else if (v.solvedProof && v.solvedProof !== e.solvedProof && (v.solvedAt ?? 0) > (e.solvedAt ?? 0)) {
			remember(e, e.solvedProof, e.solvedAt);
			e.solvedProof = v.solvedProof;
		} else if (v.solvedProof && v.solvedProof !== e.solvedProof) remember(e, v.solvedProof, v.solvedAt);
		if (v.proof && v.proof !== e.proof) {
			if (!e.proof || (v.updatedAt ?? 0) > (e.updatedAt ?? 0)) {
				remember(e, e.proof, e.updatedAt);
				if (!merged.has(id)) merged.set(id, e.proof);
				e.proof = v.proof;
				e.updatedAt = v.updatedAt;
				changed = true;
			} else remember(e, v.proof, v.updatedAt);
		}
		for (const x of [...(v.history ?? [])].reverse()) if (x.proof !== e.proof && !e.history.some((y) => y.proof === x.proof)) e.history.push(x);
		e.history.sort((a, b) => b.at - a.at);
		e.history.length = Math.min(e.history.length, HISTORY_MAX);
		if (v.notes && v.notes !== e.notes && (!e.notes || (v.notesAt ?? 0) > (e.notesAt ?? 0))) {
			e.notes = v.notes;
			e.notesAt = v.notesAt;
			changed = true;
		}
		if (v.ratingAt && (v.ratingAt ?? 0) > (e.ratingAt ?? 0) && v.rating !== e.rating) {
			e.rating = v.rating;
			e.ratingAt = v.ratingAt;
			changed = true;
		}
		e.help = Math.max(e.help ?? 0, v.help ?? 0);
		e.reveal ??= {};
		for (const [k, n] of Object.entries(v.reveal ?? {})) e.reveal[k] = Math.max(e.reveal[k] ?? 0, n);
	}
	for (const [id, v] of Object.entries(incoming.worlds)) {
		if (v.readIntro && !progress.worlds[id]?.readIntro) ((progress.worlds[id] ??= {}).readIntro = true), (changed = true);
		if (v.goAhead && !progress.worlds[id]?.goAhead) ((progress.worlds[id] ??= {}).goAhead = true), (changed = true);
	}
	for (const k of incoming.unlocked ?? []) if (!progress.unlocked.includes(k)) progress.unlocked.push(k), (changed = true);
	if (JSON.stringify(progress) !== before) save(true);
	if (!quiet || changed) emit('progress', { imported: n });
	return n;
}
