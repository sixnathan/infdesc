// Gym problems are shown blind: until a problem is solved (or its title revealed) its title, tags,
// family, source and theorem name stay hidden, because they tell which idea proves it. The gym's
// usual way in is a random draw; then "next" draws again instead of following the set's order.
import { t } from './i18n.js';
import { game, isSolved, prevLevel, nextLevel } from './game.js';
import { settings } from './store.js';
import { TOPICS, topicsOf } from './topics.js';

const KEY = 'infdesc:gym';
const read = () => {
	try {
		return JSON.parse(sessionStorage.getItem(KEY)) ?? {};
	} catch {
		return {};
	}
};
// trail: the problems drawn so far, so that "previous" goes back. Empty when not drawing at random.
export const run = { trail: [], set: null, topics: [], course: null, difficulty: null, unsolved: false, open: [], ...read() };
export function saveRun() {
	try {
		sessionStorage.setItem(KEY, JSON.stringify(run));
	} catch {
		/* private mode: kept in memory only */
	}
}

const revealed = new Set();
export const revealTitle = (l) => revealed.add(l.id);
export const isGym = (l) => l?.worldObj?.kind === 'gym';
export const isMasked = (l) => isGym(l) && !settings.gymTitles && !isSolved(l.id) && !revealed.has(l.id);
/** Drawn at random (its set isn't shown either), as opposed to opened from a set's list. */
export const isDrawn = (l) => isGym(l) && run.trail.includes(l.id);

// A number that says nothing about the topic and stays the same when problems are added.
let numbers = null;
function number(l) {
	if (!numbers) {
		numbers = new Map();
		const used = new Set();
		for (const x of game.gym.flatMap((w) => w.levels)) {
			let n = 7;
			for (const c of x.id) n = (n * 31 + c.charCodeAt(0)) >>> 0;
			n = 1000 + (n % 9000);
			while (used.has(n)) n = n === 9999 ? 1000 : n + 1;
			used.add(n);
			numbers.set(x.id, n);
		}
	}
	return numbers.get(l.id);
}

export const shownTitle = (l) => (isMasked(l) ? t('gym.problem', { n: number(l) }) : l.title);
export const shownName = (l) => (isMasked(l) ? 'problem' : l.name);
/** The statement, without the "(Book, Exercise …)" at its end while the problem is blind. */
export const shownDescription = (l) => (isMasked(l) ? l.description.replace(/\s*\((?:Book|Inspired by|From)\b(?:[^()]|\([^()]*\))*\)\.?\s*$/, '') : l.description);

/**
 * What a gym problem still needs from the story: for each world it requires (tools/extract.mjs,
 * `requires`), the levels up to the one it needs, if some of them are not solved yet.
 * [{ world, done, total, next }], in story order; empty when the player is ready.
 */
export function missing(l) {
	const out = [];
	for (const { world, through } of l.requires ?? []) {
		const w = game.worldById.get(world);
		if (!w) continue;
		const ls = w.levels.filter((x) => through == null || x.index <= through);
		const done = ls.filter((x) => isSolved(x.id)).length;
		if (done < ls.length) out.push({ world: w, done, total: ls.length, whole: through == null || ls.length === w.levels.length, next: ls.find((x) => !isSolved(x.id)), last: ls.at(-1) });
	}
	return out;
}
/** Ready: solved already, or every story level it needs is solved (or the player opens problems in any order). */
export const isReady = (l) => !isGym(l) || settings.gymAnyOrder || isSolved(l.id) || !missing(l).length;

/** Whether a problem passes the filters; `except` leaves one out. Courses belong to whole sets. */
export const matches = (l, except = null) =>
	(except === 'topics' || !run.topics.length || topicsOf(l.tags).some((x) => run.topics.includes(x.id))) &&
	(run.set || !run.course || l.worldObj.courses.includes(run.course)) &&
	(!run.difficulty || l.difficulty === run.difficulty) &&
	(except === 'unsolved' || !run.unsolved || !isSolved(l.id));

/** The topics that a story world teaches and the gym has problems on. */
export const worldTopics = (w) => TOPICS.filter((x) => x.worlds.includes(w.id) && game.gym.some((s) => s.levels.some((l) => topicsOf(l.tags).includes(x))));
/** Sets the gym to a world's topics, for a link to it. */
export function practise(w) {
	Object.assign(run, { trail: [], set: null, topics: worldTopics(w).map((x) => x.id), course: null, difficulty: null });
	saveRun();
}

// Mock exams are left out of the draw (they are for sitting whole), unless drawing within one.
const pool = () => game.gym.filter((w) => (run.set ? w.id === run.set : w.group !== 'exams')).flatMap((w) => w.levels.filter((l) => matches(l) && !isSolved(l.id) && isReady(l)));
export const canDraw = () => pool().length > 0;

/** Draws a problem not seen in this run (or, when all were, any unsolved one) and returns it. */
export function draw() {
	const all = pool().filter((l) => l.id !== run.trail.at(-1));
	const fresh = all.filter((l) => !run.trail.includes(l.id));
	const from = fresh.length ? fresh : all;
	const l = from[Math.floor(Math.random() * from.length)] ?? null;
	if (l) {
		run.trail = [...run.trail.filter((id) => id !== l.id), l.id].slice(-200);
		saveRun();
	}
	return l;
}
export function startRun(set = null) {
	run.trail = [];
	run.set = set;
	return draw();
}
export function stopRun() {
	run.trail = [];
	saveRun();
}

/** The neighbours of a problem: along the trail when drawing at random, else in its set. */
export function gymPrev(l) {
	if (!isDrawn(l)) return prevLevel(l);
	return game.levels.get(run.trail[run.trail.indexOf(l.id) - 1]) ?? null;
}
/** Null when the next problem has yet to be drawn. */
export function gymNext(l) {
	if (!isDrawn(l)) return nextLevel(l);
	return game.levels.get(run.trail[run.trail.indexOf(l.id) + 1]) ?? null;
}
