// The game data (build/game/game.json from tools/extract.mjs) and everything derived from it plus
// the player's progress: world and level order, unlocking, inventory states.
//
// normalize() is the only place that knows the JSON's field names; it accepts arrays or id-keyed
// objects and a few spellings, so small changes to the extractor's output only touch it.
import { progress, isUnlockedByHand } from './store.js';

/* global __GAME_URL__ */
const GAME_URL = typeof __GAME_URL__ !== 'undefined' ? __GAME_URL__ : '/game.json';

export let game = null;

export async function loadGame() {
	let raw = null;
	const fixture = new URLSearchParams(location.search).has('fixture');
	if (!fixture) {
		try {
			const res = await fetch(GAME_URL);
			if (res.ok && /json/.test(res.headers.get('content-type') ?? 'json')) raw = await res.json();
		} catch {}
	}
	// Until the extractor's output is part of the build, develop against the bundled sample.
	if (!raw) raw = (await import('./fixtures/game.json')).default;
	game = normalize(unpack(raw));
	return game;
}

// scripts/build.mjs ships the levels' name lists as indexes into raw.names: turn them back.
function unpack(raw) {
	const names = raw.names;
	if (!Array.isArray(names)) return raw;
	const un = (a) => (Array.isArray(a) && a.every((x) => typeof x === 'number') ? a.map((i) => names[i]) : a);
	const unAll = (o) => o && typeof o === 'object' && !Array.isArray(o) && Object.fromEntries(Object.entries(o).map(([k, v]) => [k, Array.isArray(v) ? un(v) : unAll(v) || v]));
	for (const l of Array.isArray(raw.levels) ? raw.levels : Object.values(raw.levels ?? {})) {
		for (const f of ['locked_theorems', 'allowed_tactics', 'provided_before']) if (l[f]) l[f] = un(l[f]);
		for (const f of ['inventory', 'uses']) if (l[f]) l[f] = unAll(l[f]);
	}
	return raw;
}

const list = (v) => (Array.isArray(v) ? v : typeof v === 'string' ? v.split(/\s+/).filter(Boolean) : []);
const values = (v) => (Array.isArray(v) ? v : v && typeof v === 'object' ? Object.entries(v).map(([id, x]) => ({ id, name: id, ...x })) : []);
const firstLine = (s) => (s ?? '').split('\n').find((l) => l.trim())?.replace(/^#+\s*/, '') ?? '';

export function normalize(raw) {
	const worlds = values(raw.worlds).map((w, i) => ({
		id: w.id,
		title: w.title ?? w.id,
		chapter: w.chapter ?? null,
		dependsOn: list(w.depends_on ?? w.dependsOn),
		imports: list(w.imports),
		intro: w.intro ?? '',
		conclusion: w.conclusion ?? '',
		kind: w.kind === 'gym' ? 'gym' : 'story',
		courses: list(w.courses),
		group: w.group ?? 'topics',
		lesson: w.lesson ?? '',
		levelIds: list(w.levels).map((l) => (typeof l === 'string' ? l : l.id)),
		mapIndex: i,
		levels: []
	}));
	const worldById = new Map(worlds.map((w) => [w.id, w]));
	// Levels may be listed on their own or nested inside their world.
	let rawLevels = values(raw.levels);
	if (!rawLevels.length) rawLevels = values(raw.worlds).flatMap((w) => values(w.levels).filter((l) => typeof l === 'object').map((l) => ({ world: w.id, ...l })));
	const levels = new Map();
	for (const l of rawLevels) {
		const thm = typeof l.theorem === 'object' && l.theorem ? l.theorem : {};
		const level = {
			id: l.id,
			world: l.world ?? l.id.split('.')[0],
			index: l.index ?? l.level ?? 0,
			title: l.title ?? l.id,
			intro: l.intro ?? '',
			conclusion: l.conclusion ?? '',
			paper: l.paper ?? '',
			family: l.family ?? '',
			difficulty: Number.isFinite(l.difficulty) ? l.difficulty : null,
			tags: list(l.tags),
			name: l.name ?? thm.name ?? (typeof l.theorem === 'string' ? l.theorem : null) ?? l.id.replace(/\W/g, '_'),
			signature: l.signature ?? thm.signature ?? (thm.statement !== undefined ? `${thm.binders ? thm.binders + ' ' : ''}: ${thm.statement}` : (l.statement ?? '')),
			description: l.description ?? thm.description ?? l.docstring ?? '',
			preamble: l.preamble ?? '',
			solution: l.solution ?? thm.proof ?? l.proof ?? '',
			newTactics: list(l.new_tactics ?? l.newTactics),
			newTheorems: list(l.new_theorems ?? l.newTheorems),
			newDefinitions: list(l.new_definitions ?? l.newDefinitions),
			disabledTactics: list(l.disabled_tactics ?? l.disabledTactics),
			disabledTheorems: list(l.disabled_theorems ?? l.disabledTheorems),
			tactics: l.tactics ?? l.allowed_tactics ?? l.allowedTactics ?? null,
			locked: l.locked_theorems ?? l.lockedTheorems ?? l.locked ?? null,
			provides: !!l.provides,
			boss: !!(l.boss ?? l.is_boss),
			theoremTab: l.theorem_tab ?? l.theoremTab ?? null,
			// The extractor's per-level inventory: { tactics: { new, disabled, available }, ... }.
			inv: l.inventory && typeof l.inventory === 'object' ? l.inventory : null,
			// Gym: the story levels to solve first, [{ world, through }] (through null = the whole world).
			// The intro a proof saved before the level's assumptions moved into its goal gets in front.
			goalForm: typeof l.goal_form === 'string' ? l.goal_form : '',
			requires: Array.isArray(l.requires) ? l.requires.filter((r) => r && typeof r.world === 'string') : [],
			hash: l.hash ?? null,
			raw: l
		};
		if (level.tactics) level.tactics = list(level.tactics);
		if (level.locked) level.locked = list(level.locked);
		levels.set(level.id, level);
	}
	for (const w of worlds) {
		if (!w.levelIds.length) w.levelIds = [...levels.values()].filter((l) => l.world === w.id).sort((a, b) => a.index - b.index).map((l) => l.id);
		w.levels = w.levelIds.map((id) => levels.get(id)).filter(Boolean);
		w.levels.forEach((l, i) => {
			l.index = i + 1;
			l.worldObj = w;
		});
		// "Completed" means the boss is solved (the last level if none is flagged).
		const rw = values(raw.worlds).find((x) => x.id === w.id);
		w.boss = levels.get(rw?.completed_by) ?? w.levels.find((l) => l.boss) ?? w.levels.at(-1) ?? null;
		if (w.boss && !w.levels.some((l) => l.boss)) w.boss.boss = w.levels.length > 1;
	}
	for (const [id, l] of levels) if (!l.worldObj) levels.delete(id);

	// Worlds in dependency order (stable by map order), then levels in order: the game's order.
	const sorted = [];
	const seen = new Set();
	const visit = (w, stack = new Set()) => {
		if (seen.has(w.id) || stack.has(w.id)) return;
		stack.add(w.id);
		for (const d of w.dependsOn) if (worldById.has(d)) visit(worldById.get(d), stack);
		seen.add(w.id);
		sorted.push(w);
	};
	worlds.forEach((w) => visit(w));
	// Gym sets are practice, not part of the story: not on the map, not in the game's order.
	const gym = sorted.filter((w) => w.kind === 'gym');
	const story = sorted.filter((w) => w.kind !== 'gym');
	const order = story.flatMap((w) => w.levels);
	order.forEach((l, i) => (l.order = i));
	gym.flatMap((w) => w.levels).forEach((l, i) => (l.order = order.length + i));

	const edges = normalizeEdges(raw, worlds, worldById).filter((e) => worldById.get(e.to)?.kind !== 'gym' && worldById.get(e.from)?.kind !== 'gym');

	// Ancestor worlds of each world, through edges of every kind: their items count as known.
	for (const w of worlds) {
		const anc = new Set();
		const stack = edges.filter((e) => e.to === w.id).map((e) => e.from);
		while (stack.length) {
			const d = stack.pop();
			if (anc.has(d) || !worldById.has(d)) continue;
			anc.add(d);
			stack.push(...edges.filter((e) => e.to === d).map((e) => e.from));
		}
		w.ancestors = anc;
	}

	const inv = raw.inventory ?? {};
	const inventory = {};
	for (const kind of ['tactics', 'theorems', 'definitions']) {
		inventory[kind] = new Map();
		for (const item of values(inv[kind])) {
			const name = item.name ?? item.id;
			inventory[kind].set(name, {
				name,
				kind,
				summary: item.summary ?? firstLine(item.doc),
				doc: item.doc ?? item.summary ?? '',
				level: item.level ?? item.introduced ?? (typeof item.introducedIn === 'object' ? item.introducedIn?.level : item.introducedIn) ?? null,
				statement: item.statement ?? item.type ?? item.signature ?? null,
				shape: plusOne(item.shape) ?? null,
				provided: !!item.provenIn,
				category: item.category ?? item.tab ?? null,
				// Definitions: the paragraph that defines it, and the words that open it in level text.
				definition: item.definition ?? null,
				terms: item.terms ?? []
			});
		}
	}
	// Items a level introduces without a doc entry still appear (with no docs).
	const kindField = { tactics: 'newTactics', theorems: 'newTheorems', definitions: 'newDefinitions' };
	for (const l of order)
		for (const [kind, field] of Object.entries(kindField))
			for (const name of l[field]) {
				const item = inventory[kind].get(name);
				if (!item) inventory[kind].set(name, { name, kind, summary: '', doc: '', level: l.id, statement: null });
				else item.level ??= l.id;
			}

	// A level with `provides: true` adds its theorem to the inventory once it is solved.
	for (const l of order)
		if (l.provides && !inventory.theorems.has(l.name))
			inventory.theorems.set(l.name, { name: l.name, kind: 'theorems', summary: firstLine(l.description), doc: l.description, level: l.id, statement: `theorem ${l.name} ${l.signature}`, provided: true, category: null });
		else if (l.provides) Object.assign(inventory.theorems.get(l.name), { provided: true, level: inventory.theorems.get(l.name).level ?? l.id });

	for (const kind of Object.keys(inventory)) for (const item of inventory[kind].values()) item.levelObj = levels.get(item.level) ?? null;

	// Gym sets may use everything the story teaches.
	for (const w of gym) w.ancestors = new Set(story.map((x) => x.id));
	return { title: raw.title ?? 'An Infinite Descent', hash: raw.hash ?? raw.version ?? null, worlds: worlds.filter((w) => w.kind !== 'gym'), gym, worldById, levels, order, inventory, edges, raw };
}

// World edges: { from (prerequisite), to, kind, items: [names it supplies], reason, display }.
// kind follows the book's Preface table: 'essential' | 'recommended' | 'useful'. `display` marks
// the transitive reduction (over essential edges), the edges the map draws. Taken from game.json when it has them
// (`edges`, or `graph.edges`, or per-world `depends_on` objects / `reasons`), else derived.
const kindOf = (k) => (k === 'recommended' || k === 'useful' ? k : 'essential');

function normalizeEdges(raw, worlds, worldById) {
	const given = values(raw.edges ?? raw.graph?.edges ?? raw.dependencies);
	const byKey = new Map();
	const key = (a, b) => `${a}→${b}`;
	const add = (from, to, kind) => {
		if (!worldById.has(from) || !worldById.has(to) || from === to) return null;
		if (!byKey.has(key(from, to))) byKey.set(key(from, to), { from, to, kind, items: [], reason: '', display: null });
		return byKey.get(key(from, to));
	};
	for (const w of worlds) for (const d of w.dependsOn) add(d, w.id, 'essential');
	for (const w of values(raw.worlds)) {
		for (const d of list(w.recommends ?? w.recommended)) add(d, w.id, 'recommended');
		for (const d of list(w.useful ?? w.also_useful)) add(d, w.id, 'useful');
	}
	for (const e of given) {
		const from = e.from ?? e.source ?? e.dependency;
		const to = e.to ?? e.target ?? e.world;
		const edge = add(from, to, kindOf(e.kind));
		if (!edge) continue;
		if (e.kind) edge.kind = kindOf(e.kind);
		edge.items = list(e.items ?? e.supplies ?? e.provides ?? []);
		edge.reason = e.reason ?? e.text ?? '';
		if (e.display !== undefined || e.reduced !== undefined || e.reduction !== undefined) edge.display = !!(e.display ?? e.reduced ?? e.reduction);
	}
	for (const w of values(raw.worlds)) {
		const r = w.reasons ?? w.depends_reasons;
		if (!r || typeof r !== 'object') continue;
		for (const [d, v] of Object.entries(r)) {
			const edge = byKey.get(key(d, w.id));
			if (!edge) continue;
			if (typeof v === 'string') edge.reason ||= v;
			else {
				edge.items = edge.items.length ? edge.items : list(v.items ?? v.supplies);
				edge.reason ||= v.reason ?? v.text ?? '';
			}
		}
	}
	const reduction = raw.reduction ?? raw.graph?.reduction ?? raw.graph?.reduced;
	if (reduction) {
		const keep = new Set(values(reduction).map((e) => (Array.isArray(e) ? key(e[0], e[1]) : key(e.from, e.to))));
		for (const [k, e] of byKey) e.display = keep.has(k);
	}
	// Transitive reduction where not given: drop a→c when c is reachable from a another way.
	const succ = (id) => [...byKey.values()].filter((e) => e.from === id && e.kind === 'essential').map((e) => e.to);
	const reachable = (from, to, skip) => {
		const stack = succ(from).filter((x) => x !== skip);
		const seen = new Set();
		while (stack.length) {
			const x = stack.pop();
			if (x === to) return true;
			if (seen.has(x)) continue;
			seen.add(x);
			stack.push(...succ(x));
		}
		return false;
	};
	for (const e of byKey.values()) if (e.display === null) e.display = e.kind === 'essential' ? !reachable(e.from, e.to, e.to) : !reachable(e.from, e.to, null);
	return [...byKey.values()];
}

// ---- progress-derived state ---------------------------------------------------------------------

export const isSolved = (id) => !!progress.levels[id]?.solved;
export const needsRecheck = (id) => {
	const p = progress.levels[id];
	const l = game.levels.get(id);
	return !!(p?.solved && l?.hash && p.hash && p.hash !== l.hash);
};

export function worldStats(w) {
	const solved = w.levels.filter((l) => isSolved(l.id)).length;
	return { solved, total: w.levels.length };
}
export const allSolved = (w) => w.levels.length > 0 && w.levels.every((l) => isSolved(l.id));

/** Edges into `w`, with their kind ('essential' | 'recommended' | 'useful') and reasons. */
export const edgesInto = (w) => game.edges.filter((e) => e.to === w.id);
const requiredInto = (w) => edgesInto(w).filter((e) => e.kind === 'essential');

/** Essential prerequisite worlds of `w` that are not fully solved yet. */
export const missingPrereqs = (w) => requiredInto(w).map((e) => game.worldById.get(e.from)).filter((d) => d && !allSolved(d));

/**
 * Nothing is ever locked. A world is "recommended" once every level of each essential
 * prerequisite world is solved; before that, opening it shows a one-time notice.
 */
export const worldRecommended = (w) => missingPrereqs(w).length === 0;

/** The first unsolved level of a world (highlighted as "next"). */
export const nextUnsolved = (w) => w.levels.find((l) => !isSolved(l.id)) ?? null;

/**
 * A solved level is "skipped ahead" while its world is not recommended yet, or while an earlier
 * level of its world is unsolved. Derived, so it clears by itself.
 */
export function skippedAhead(l) {
	if (!isSolved(l.id)) return false;
	if (!worldRecommended(l.worldObj)) return true;
	return l.worldObj.levels.slice(0, l.index - 1).some((x) => !isSolved(x.id));
}

/** 'done' | 'progress' | 'recommended' | 'ahead' (prerequisites not finished yet) */
export function worldState(w) {
	if (allSolved(w)) return 'done';
	if (w.levels.some((l) => isSolved(l.id) || progress.levels[l.id]?.proof)) return 'progress';
	return worldRecommended(w) ? 'recommended' : 'ahead';
}

/** 'done' | 'recheck' | 'next' | 'open' */
export function levelState(l) {
	if (isSolved(l.id)) return needsRecheck(l.id) ? 'recheck' : 'done';
	return nextUnsolved(l.worldObj) === l ? 'next' : 'open';
}

export const prevLevel = (l) => l.worldObj.levels[l.index - 2] ?? null;
export const nextLevel = (l) => l.worldObj.levels[l.index] ?? null;

/** Worlds that build on `w` (the next ones to suggest). */
export const childWorlds = (w) => game.edges.filter((e) => e.from === w.id && e.kind === 'essential').map((e) => game.worldById.get(e.to));

/** The level to continue with: the last one played if unsolved, else the first open unsolved one. */
export function continueLevel() {
	const last = progress.last && game.levels.get(progress.last);
	if (last && !isSolved(last.id)) return last;
	if (last) {
		const n = nextLevel(last);
		if (n && !isSolved(n.id)) return n;
	}
	return game.order.find((l) => !isSolved(l.id) && worldRecommended(l.worldObj)) ?? game.order.find((l) => !isSolved(l.id)) ?? last ?? game.order[0] ?? null;
}

export const hasProgress = () => Object.values(progress.levels).some((p) => p.solved || p.proof);

// ---- rules and inventory --------------------------------------------------------------------------

// Levels whose items count as known in `l`: earlier levels of its world and all levels of the
// worlds it (transitively) depends on.
function earlierLevels(l) {
	const w = l.worldObj;
	return game.order.filter((x) => (x.world === w.id && x.index < l.index) || w.ancestors.has(x.world));
}

/** For each inventory kind: Map name -> 'new' | 'unlocked' | 'disabled' | 'locked', for level `l`. */
export function inventoryStates(l) {
	if (l.inv) return extractedStates(l);
	const earlier = earlierLevels(l);
	const out = {};
	const fields = { tactics: ['newTactics', 'disabledTactics'], theorems: ['newTheorems', 'disabledTheorems'], definitions: ['newDefinitions', null] };
	for (const [kind, [newF, disF]] of Object.entries(fields)) {
		const known = new Set(earlier.flatMap((x) => x[newF]));
		// Theorems proved in the game join the inventory once their level is solved.
		if (kind === 'theorems') for (const x of game.order) if (x.provides && x !== l && isSolved(x.id)) known.add(x.name);
		const states = new Map();
		for (const name of game.inventory[kind].keys()) {
			let st = known.has(name) ? 'unlocked' : 'locked';
			if (st === 'locked' && isUnlockedByHand(kind, name)) st = 'unlocked';
			if (l[newF].includes(name)) st = 'new';
			if (disF && l[disF].includes(name)) st = 'disabled';
			states.set(name, st);
		}
		// The level's own allowed list, if the extractor gives one, has the last word on tactics.
		if (kind === 'tactics' && l.tactics)
			for (const [name, st] of states) if (st !== 'new' && st !== 'disabled') states.set(name, l.tactics.includes(name) || isUnlockedByHand(kind, name) ? 'unlocked' : 'locked');
		out[kind] = states;
	}
	return out;
}

// States from the extractor's per-level lists; anything else is locked.
function extractedStates(l) {
	const out = {};
	for (const kind of ['tactics', 'theorems', 'definitions']) {
		const lists = l.inv[kind] ?? {};
		const states = new Map();
		for (const name of game.inventory[kind].keys()) {
			let st = 'locked';
			if ((lists.available ?? []).includes(name)) st = 'unlocked';
			else if (isUnlockedByHand(kind, name)) st = 'unlocked';
			if ((lists.new ?? []).includes(name)) st = 'new';
			if ((lists.disabled ?? []).includes(name)) st = 'disabled';
			states.set(name, st);
		}
		if (kind === 'theorems') for (const x of game.order) if (x.provides && x !== l && isSolved(x.id) && states.get(x.name) === 'locked') states.set(x.name, 'unlocked');
		out[kind] = states;
	}
	return out;
}

/** Tactics allowed in `l` (for the level document's #game_tactics). */
export function allowedTactics(l) {
	if (l.tactics) return [...new Set([...l.tactics.filter((x) => !l.disabledTactics.includes(x)), ...progress.unlocked.filter((k) => k.startsWith('tactics:')).map((k) => k.slice(8))])];
	const st = inventoryStates(l).tactics;
	return [...st].filter(([, s]) => s === 'new' || s === 'unlocked').map(([n]) => n);
}

/** Theorems locked in `l` (for #game_locked). */
export function lockedTheorems(l) {
	if (l.locked) return l.locked.filter((n) => !isUnlockedByHand('theorems', n) || l.disabledTheorems.includes(n));
	const st = inventoryStates(l).theorems;
	return [...st].filter(([, s]) => s === 'locked' || s === 'disabled').map(([n]) => n);
}

/** The imports a world's level documents start with. */
export const worldImports = (w) => ['GameKit', ...w.imports.filter((m) => m !== 'GameKit')];

// Lean prints `n.succ` in a few library statements; the player knows it as `n + 1`.
function plusOne(shape) {
	if (!shape) return null;
	const fix = (s) => s.replace(/\b(\w+)\.succ\b/g, (m, n, i, all) => (i === 0 && !/^\./.test(all.slice(m.length)) ? `${n} + 1` : `(${n} + 1)`));
	return { ...shape, lhs: fix(shape.lhs), rhs: fix(shape.rhs), concl: fix(shape.concl) };
}
