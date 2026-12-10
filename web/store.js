// Settings and progress, kept in localStorage.
//
// Progress is keyed by stable level ids, so content updates never lose it:
//   { schema: 2, levels: { [levelId]: { proof, solved, hash, solvedAt, updatedAt, help, reveal } },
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
	document.querySelector('meta[name=theme-color]')?.setAttribute('content', dark ? '#15191b' : '#ffffff');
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
			reveal: cleanReveal(v.reveal)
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
}
globalThis.addEventListener?.('pagehide', () => save(true));

export const levelProgress = (id) => progress.levels[id];

function entry(id) {
	return (progress.levels[id] ??= { proof: '', solved: false, hash: null, solvedAt: null, updatedAt: null, help: 0, reveal: {} });
}

export function saveProof(id, proof) {
	const e = entry(id);
	if (e.proof === proof) return;
	e.proof = proof;
	e.updatedAt = Date.now();
	save();
}

export function markSolved(id, hash) {
	const e = entry(id);
	const was = e.solved && e.hash === hash;
	e.solved = true;
	e.hash = hash ?? null;
	e.solvedAt ??= Date.now();
	save(true);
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

/** Merges imported progress: solved stays solved; a newer proof text wins. */
export function mergeProgress(incoming) {
	let n = 0;
	for (const [id, v] of Object.entries(incoming.levels)) {
		const e = entry(id);
		n++;
		if (v.solved && (!e.solved || !e.hash)) {
			e.solved = true;
			e.hash = v.hash;
			e.solvedAt = v.solvedAt ?? e.solvedAt;
			if (v.proof) e.proof = v.proof;
		} else if (v.proof && (!e.proof || (v.updatedAt ?? 0) > (e.updatedAt ?? 0)) && !e.solved) {
			e.proof = v.proof;
			e.updatedAt = v.updatedAt;
		}
		e.help = Math.max(e.help ?? 0, v.help ?? 0);
		e.reveal ??= {};
		for (const [k, n] of Object.entries(v.reveal ?? {})) e.reveal[k] = Math.max(e.reveal[k] ?? 0, n);
	}
	for (const [id, v] of Object.entries(incoming.worlds)) {
		if (v.readIntro) (progress.worlds[id] ??= {}).readIntro = true;
		if (v.goAhead) (progress.worlds[id] ??= {}).goAhead = true;
	}
	for (const k of incoming.unlocked ?? []) if (!progress.unlocked.includes(k)) progress.unlocked.push(k);
	save(true);
	emit('progress', { imported: n });
	return n;
}
