#!/usr/bin/env node
// Reads the game content and writes build/game/game.json (+ build/game/docs/<level id>.lean, the
// document the browser checks for each level with `sorry` as the player's proof).
// Usage: node tools/extract.mjs [--quiet] [--no-lean]     exit status 1 on any validation error
//   Inventory signatures come from native Lean (`#check`, cached in build/game/signatures.json);
//   --no-lean skips that step (signatures of uncached items stay null).
//
// Content format
// ==============
// content/<NN>-<world-slug>/world.yaml:
//     id: logic                         stable world id (never renamed)
//     title: Logic
//     chapter: "1.1"                    textbook section(s)
//     depends_on: [tutorial, {id: sets, reason: "why"}]   essential prerequisite worlds
//     recommends: [numbers]             recommended prerequisites (optional; same entry forms)
//     useful: [functions]               useful prerequisites (optional; same entry forms)
//     imports: [Mathlib.Tactic.Use, ...]    beyond GameKit; every level imports exactly these
//     intro: |
//       Markdown.
//     kind: gym                         optional: a practice set (not on the map; may use every
//                                       tactic and theorem of the story worlds)
//     courses: [21-127, 15-151]         optional (gym): the courses whose material it practises
//     group: variations                 (gym) section of the Gym page: variations | exams | topics | book | drills
// content/<NN>-<world-slug>/lesson.md: optional, the world's mathematics as a reading (markdown).
// content/<NN>-<world-slug>/<NN>-<level-slug>.lean, levels in NN order, each a Lean file:
//     import GameKit
//     import ...                        exactly the world's imports
//     /-!
//     ---
//     id: <world id>.<slug>             stable level id
//     title: ...
//     new_tactics: a b                  space-separated (all list fields); introduced here
//     new_theorems: Foo.bar             inventory theorems introduced here
//     new_definitions: Foo              inventory definitions introduced here
//     disabled_tactics: simp            available earlier but not in this level
//     disabled_theorems: Foo.baz
//     blocked_theorems: Nat.foo         Mathlib names outside the inventory that would skip the
//                                       level; locked but never shown (unknown names are ignored)
//     provides: true                    the level's theorem becomes an inventory theorem
//     boss: true                        solving this level completes the world (default: last level)
//     difficulty: 2                     optional, 1-3 (gym problems)
//     tags: induction divisibility      optional, space-separated (gym problems)
//     family: The pigeonhole principle   optional (gym): problems on one idea, listed under this heading
//     goal_form: intro hs x h            set by tools/goal-form.mjs: the intro a proof saved before the
//                                       assumptions moved into the goal gets added in front
//     needs: relations functions          optional (gym): story worlds a player must have completed
//                                       for the ideas this problem needs (see `requires` below)
//     ---
//     # Intro                           (this heading is dropped)
//     Markdown.
//     -/
//     <preamble: open / variable / local definitions / helper theorems, verbatim>
//     /-- Statement description (markdown). -/
//     theorem <name> <binders> : <statement> := by       (the last top-level theorem)
//       <sample solution, with `hint` steps>
//     /-!
//     # Conclusion                      (this heading is dropped)
//     Markdown.
//     # On paper                        optional: the same proof as a mathematician writes it
//     Markdown.
//     -/
// content/<world>/docs/{tactics,theorems,definitions}/<name>.md: one per inventory item in the
// whole game; first line is a one-line summary, the rest markdown.
//
// Rules computed here
// ===================
// A world may use what is introduced by the worlds reachable from it through depends_on and
// recommends and useful edges (any strength), and by earlier levels (or the same level) of the same world. The tactics,
// theorems and definitions a level's statement and sample solution use are detected (tactics by
// leading keyword, others by identifier) and any use outside that set is a "hidden prerequisite"
// error. Allowed tactics of a level = tactics introduced in that set + this level's new_tactics
// - disabled_tactics. Locked theorems = inventory theorems not in that set + disabled_theorems.
// Theorems of `provides` levels in that set are declared (as axioms) in the level document.
//
// game.json
// =========
// { worlds: [...], levels: [...], inventory: {tactics, theorems, definitions},
//   graph: { order, edges: [{from, to, kind, items, reason}], reduced: [...] } }
// An edge goes from the prerequisite (`from`) to the world that depends on it (`to`); `kind` is
// essential | recommended | useful; `items` are the inventory items it supplies to `to` (used there and
// introduced in `from`, or in worlds reached only through `from`); `reason` is world.yaml's.
// `reduced` drops, for drawing, every edge implied by another path of edges at least as strong;
// validation uses the full graph. World status (frontend): a world is recommended to play once
// the worlds behind its essential edges are done; a world is done when its `completed_by` level
// (the boss level, else the last level) is solved.

import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { basename, dirname, join, relative } from 'node:path';
import { fileURLToPath } from 'node:url';
import { topicsOf } from '../web/topics.js';
import { parseYaml } from './yaml-lite.mjs';
import { buildLevelDocument, signature } from './level-doc.mjs';
import { CONCEPTS, conceptsIn } from './concepts.mjs';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');

const LIST_FIELDS = ['new_tactics', 'new_theorems', 'new_definitions', 'disabled_tactics', 'disabled_theorems', 'blocked_theorems'];
const LEVEL_FIELDS = new Set(['id', 'title', 'provides', 'boss', 'theorem_tab', 'difficulty', 'tags', 'family', 'needs', 'goal_form', ...LIST_FIELDS]);
const WORLD_FIELDS = new Set(['id', 'title', 'chapter', 'depends_on', 'recommends', 'useful', 'imports', 'intro', 'kind', 'courses', 'group']);
// world.yaml field -> edge kind, strongest first.
const EDGE_FIELDS = [
	['depends_on', 'essential'],
	['recommends', 'recommended'],
	['useful', 'useful']
];
const ALL_EDGE_FIELDS = EDGE_FIELDS.map(([f]) => f);
const KINDS = ['tactics', 'theorems', 'definitions'];

const sha = (s) => createHash('sha256').update(s).digest('hex');

// ---------------------------------------------------------------------------------------------
// Lean text helpers

/** Replaces comments and string literals by spaces (keeps offsets and newlines). */
export function blankCommentsAndStrings(src) {
	let out = '';
	let i = 0;
	const blank = (s) => s.replace(/[^\n]/g, ' ');
	while (i < src.length) {
		if (src.startsWith('--', i)) {
			const j = src.indexOf('\n', i);
			const end = j < 0 ? src.length : j;
			out += blank(src.slice(i, end));
			i = end;
		} else if (src.startsWith('/-', i)) {
			let depth = 0;
			let j = i;
			while (j < src.length) {
				if (src.startsWith('/-', j)) {
					depth++;
					j += 2;
				} else if (src.startsWith('-/', j)) {
					depth--;
					j += 2;
					if (depth === 0) break;
				} else j++;
			}
			out += blank(src.slice(i, j));
			i = j;
		} else if (src[i] === '"') {
			let j = i + 1;
			while (j < src.length && src[j] !== '"') j += src[j] === '\\' ? 2 : 1;
			out += blank(src.slice(i, j + 1));
			i = j + 1;
		} else if (src[i] === "'" && /^'(\\.|[^\\'\n])'/u.test(src.slice(i, i + 4))) {
			// character literal
			const m = src.slice(i).match(/^'(\\.|[^\\'\n])'/u);
			out += blank(m[0]);
			i += m[0].length;
		} else {
			out += src[i++];
		}
	}
	return out;
}

const OPEN = { '(': ')', '[': ']', '{': '}', '⟨': '⟩', '⦃': '⦄' };
const CLOSE = new Set(Object.values(OPEN));

/** Splits `name binders : statement := ...` (text after `theorem `). */
function splitTheorem(text) {
	const clean = blankCommentsAndStrings(text);
	const nameMatch = clean.match(/^\s*(\S+)/);
	if (!nameMatch) return null;
	const name = nameMatch[1];
	let depth = 0;
	let colon = -1;
	let assign = -1;
	for (let i = nameMatch[0].length; i < clean.length; i++) {
		const c = clean[i];
		if (OPEN[c]) depth++;
		else if (CLOSE.has(c)) depth--;
		else if (depth === 0 && c === ':' && clean[i + 1] === '=') {
			assign = i;
			break;
		} else if (depth === 0 && c === ':' && colon < 0 && /\s/.test(clean[i + 1] ?? ' ')) colon = i;
	}
	if (colon < 0 || assign < 0) return null;
	return {
		name,
		binders: text.slice(nameMatch[0].length, colon).trim(),
		statement: text.slice(colon + 1, assign).trim(),
		rest: text.slice(assign + 2)
	};
}

function dedent(lines) {
	const ind = Math.min(...lines.filter((l) => l.trim()).map((l) => l.match(/^ */)[0].length));
	return lines.map((l) => (l.trim() ? l.slice(Number.isFinite(ind) ? ind : 0) : '')).join('\n');
}

const stripHeading = (md, heading) =>
	md.replace(new RegExp(`^\\s*#\\s+${heading}\\s*\\n`, 'i'), '').trim();

/** Words of a space-separated front-matter list field. */
const words = (v) => (v == null || v === '' ? [] : String(v).split(/\s+/).filter(Boolean));

// ---------------------------------------------------------------------------------------------
// Level files

export function parseLevel(src, file) {
	const errors = [];
	const fail = (m) => {
		errors.push(`${file}: ${m}`);
		return { errors };
	};
	src = src.replace(/\r\n?/g, '\n');
	const imports = [];
	for (const m of src.matchAll(/^import\s+(\S+)/gm)) imports.push(m[1]);

	const start = src.indexOf('/-!');
	if (start < 0) return fail('missing the /-! ... -/ block with the front matter');
	const end = src.indexOf('-/', start + 3);
	if (end < 0) return fail('unterminated /-! block');
	const block = src.slice(start + 3, end);
	const fm = block.match(/^\s*---\n([\s\S]*?)\n---[ \t]*(?:\n|$)/);
	if (!fm) return fail('the first /-! block must start with --- front matter ---');
	let meta;
	try {
		meta = parseYaml(fm[1], `${file} (front matter)`);
	} catch (e) {
		return fail(e.message);
	}
	for (const k of Object.keys(meta)) if (!LEVEL_FIELDS.has(k)) errors.push(`${file}: unknown front-matter field ${k}`);
	const intro = stripHeading(block.slice(fm[0].length), 'Intro');

	const after = src.slice(end + 2);
	const afterClean = blankCommentsAndStrings(after);
	const thmRe = /^theorem\s/gm;
	const thms = [...afterClean.matchAll(thmRe)];
	// The exercise is the last top-level `theorem`; earlier ones (helper lemmas) are preamble.
	if (!thms.length) return fail('no top-level `theorem` (the exercise)');
	const thmAt = thms[thms.length - 1].index;
	// The docstring immediately before the theorem.
	let description = '';
	let preambleEnd = thmAt;
	const docStart = after.lastIndexOf('/--', thmAt);
	const docMatch = docStart < 0 ? null : after.slice(docStart, thmAt).match(/^\/--([\s\S]*?)-\/\s*$/);
	if (docMatch) {
		description = docMatch[1].trim();
		preambleEnd = thmAt - docMatch[0].length;
	}
	const preamble = after.slice(0, preambleEnd).replace(/^\s*\n/, '').replace(/\s+$/, '');

	// Conclusion: the first /-! block after the theorem.
	const concMatch = /^\/-!/m.exec(after.slice(thmAt));
	const concAt = concMatch ? thmAt + concMatch.index : -1;
	const thmText = after.slice(thmAt + 'theorem'.length, concAt < 0 ? after.length : concAt);
	let conclusion = '';
	let paper = '';
	if (concAt >= 0) {
		const concEnd = after.indexOf('-/', concAt + 3);
		conclusion = stripHeading(after.slice(concAt + 3, concEnd < 0 ? after.length : concEnd), 'Conclusion');
		const paperAt = conclusion.search(/^# On paper[ \t]*$/m);
		if (paperAt >= 0) {
			paper = conclusion.slice(paperAt).replace(/^# On paper[ \t]*\n?/, '').trim();
			conclusion = conclusion.slice(0, paperAt).trim();
		}
		if (after.slice(concEnd + 2).trim()) errors.push(`${file}: unexpected text after the conclusion`);
	}
	const parts = splitTheorem(thmText);
	if (!parts) return fail('could not read `theorem <name> <binders> : <statement> := by`');
	const byMatch = parts.rest.match(/^\s*by\b[ \t]*/);
	if (!byMatch) return fail('the sample solution must be a tactic proof `:= by ...`');
	let body = parts.rest.slice(byMatch[0].length);
	let firstLine = '';
	if (!body.startsWith('\n')) {
		const nl = body.indexOf('\n');
		firstLine = (nl < 0 ? body : body.slice(0, nl)).trim();
		body = nl < 0 ? '' : body.slice(nl);
	}
	const lines = body.replace(/^\n/, '').replace(/\s+$/, '').split('\n');
	const solution = [firstLine, dedent(lines)].filter((s) => s.trim()).join('\n');

	const level = {
		id: meta.id,
		title: meta.title ?? '',
		intro,
		conclusion,
		paper,
		family: meta.family ? String(meta.family) : '',
		goal_form: meta.goal_form ? String(meta.goal_form) : '',
		needs: typeof meta.needs === 'string' ? meta.needs.split(/\s+/).filter(Boolean) : Array.isArray(meta.needs) ? meta.needs.map(String) : [],
		difficulty: meta.difficulty == null ? null : Number(meta.difficulty),
		tags: typeof meta.tags === 'string' ? meta.tags.split(/\s+/).filter(Boolean) : Array.isArray(meta.tags) ? meta.tags.map(String) : [],
		description,
		preamble,
		imports,
		theorem: { name: parts.name, binders: parts.binders, statement: parts.statement },
		solution,
		provides: meta.provides === true,
		theorem_tab: meta.theorem_tab == null ? null : String(meta.theorem_tab),
		boss: meta.boss === true
	};
	for (const f of LIST_FIELDS) level[f] = words(meta[f]);
	if (!level.id) errors.push(`${file}: missing id`);
	if (!level.title) errors.push(`${file}: missing title`);
	return { level, errors };
}

// ---------------------------------------------------------------------------------------------
// Usage detection

/** Leading keywords of the tactics in a proof (heuristic, see header). */
export function tacticWords(proof) {
	const clean = blankCommentsAndStrings(proof);
	const found = new Set();
	const take = (piece) => {
		let s = piece.trim();
		for (;;) {
			const before = s;
			s = s.replace(/^[·.]\s*/, '');
			if (/^(\||case\b|next\b)/.test(s) && s.includes('=>')) s = s.slice(s.indexOf('=>') + 2).trim();
			if (s === before) break;
		}
		const m = s.match(/^[A-Za-z_][\w']*[!?]?/);
		if (m) found.add(m[0]);
	};
	for (const line of clean.split('\n')) {
		// New tactics start after `;`, `<;>` and `by`.
		const pieces = line.split(/<;>|;|\bby\b/);
		pieces.forEach((p, i) => (i === 0 || p.trim() ? take(p) : null));
	}
	found.delete('hint');
	found.delete('sorry');
	return found;
}

const IDENT_RE = /[\p{L}_][\p{L}\p{N}_'!?₀-₉.]*/gu;

/** Opened namespaces in a preamble (`open A B in` / `open A B`). */
function openedNamespaces(preamble) {
	const out = [];
	for (const m of blankCommentsAndStrings(preamble).matchAll(/^\s*open\s+([^\n]*)/gm))
		for (const w of m[1].split(/\s+/)) if (/^[\p{L}_][\p{L}\p{N}_.]*$/u.test(w) && w !== 'in' && w !== 'scoped') out.push(w);
	return out;
}

/** Inventory names (of `names`) mentioned in `text`, honouring `open`ed namespaces. */
function identifierUses(text, names, opens) {
	const used = new Set();
	const clean = blankCommentsAndStrings(text);
	const toks = new Set(clean.match(IDENT_RE) ?? []);
	for (const n of names) {
		if (toks.has(n) || toks.has('_root_.' + n)) used.add(n);
		else
			for (const ns of opens)
				if (n.startsWith(ns + '.') && toks.has(n.slice(ns.length + 1))) used.add(n);
	}
	return used;
}

// ---------------------------------------------------------------------------------------------
// Worlds and the game

function parseEdges(v, field, where, errors) {
	if (v == null) return [];
	if (!Array.isArray(v)) {
		errors.push(`${where}: ${field} must be a list`);
		return [];
	}
	return v.flatMap((e) => {
		if (typeof e === 'string') return [{ id: e, reason: '' }];
		if (e && typeof e === 'object' && typeof e.id === 'string') return [{ id: e.id, reason: e.reason ?? '' }];
		errors.push(`${where}: bad ${field} entry ${JSON.stringify(e)}`);
		return [];
	});
}

export function extract(root = ROOT) {
	const errors = [];
	const warnings = [];
	const contentDir = join(root, 'content');
	const worldDirs = readdirSync(contentDir, { withFileTypes: true })
		// SKIP_WORLDS=<regex>: leave out worlds still being written (a deploy while they are in progress).
		.filter((d) => d.isDirectory() && /^\d+-/.test(d.name) && !(process.env.SKIP_WORLDS && new RegExp(process.env.SKIP_WORLDS).test(d.name)))
		.map((d) => d.name)
		.sort();

	const worlds = [];
	const levels = [];
	const docs = { tactics: new Map(), theorems: new Map(), definitions: new Map() };

	for (const dir of worldDirs) {
		const wdir = join(contentDir, dir);
		const yamlPath = join(wdir, 'world.yaml');
		const rel = relative(root, yamlPath);
		if (!existsSync(yamlPath)) {
			errors.push(`${rel}: missing`);
			continue;
		}
		let y;
		try {
			y = parseYaml(readFileSync(yamlPath, 'utf8'), rel);
		} catch (e) {
			errors.push(e.message);
			continue;
		}
		for (const k of Object.keys(y)) if (!WORLD_FIELDS.has(k)) errors.push(`${rel}: unknown field ${k}`);
		for (const k of ['id', 'title', 'chapter']) if (y[k] == null || y[k] === '') errors.push(`${rel}: missing ${k}`);
		const world = {
			id: String(y.id ?? dir),
			dir,
			title: String(y.title ?? ''),
			chapter: String(y.chapter ?? ''),
			depends_on: parseEdges(y.depends_on ?? [], 'depends_on', rel, errors),
			recommends: parseEdges(y.recommends ?? [], 'recommends', rel, errors),
			useful: parseEdges(y.useful ?? [], 'useful', rel, errors),
			imports: Array.isArray(y.imports) ? y.imports.map(String) : (errors.push(`${rel}: imports must be a list`), []),
			intro: String(y.intro ?? '').trim(),
			kind: y.kind === 'gym' ? 'gym' : 'story',
			courses: Array.isArray(y.courses) ? y.courses.map(String) : [],
			group: String(y.group ?? 'topics'),
			lesson: existsSync(join(wdir, 'lesson.md')) ? readFileSync(join(wdir, 'lesson.md'), 'utf8').trim() : '',
			levels: []
		};
		if (y.kind != null && y.kind !== 'gym') errors.push(`${rel}: kind must be gym`);
		if (!['variations', 'exams', 'topics', 'book', 'drills'].includes(world.group)) errors.push(`${rel}: unknown group ${world.group}`);
		worlds.push(world);

		const files = readdirSync(wdir).filter((f) => /^\d+-.*\.lean$/.test(f)).sort();
		if (!files.length) warnings.push(`${relative(root, wdir)}: no levels`);
		files.forEach((f, idx) => {
			const path = join(wdir, f);
			const r = parseLevel(readFileSync(path, 'utf8'), relative(root, path));
			errors.push(...r.errors);
			if (!r.level) return;
			const level = { ...r.level, world: world.id, index: idx + 1, file: relative(root, path) };
			if (level.id && !level.id.startsWith(world.id + '.'))
				errors.push(`${level.file}: id ${level.id} must start with "${world.id}."`);
			if (world.kind === 'gym' && !topicsOf(level.tags).length) errors.push(`${level.file}: no tag belongs to a gym topic (web/topics.js)`);
			const want = ['GameKit', ...world.imports];
			if (level.imports.join('\n') !== want.join('\n'))
				errors.push(`${level.file}: imports must be exactly GameKit + world.yaml's imports, in order (${want.join(', ')})`);
			delete level.imports;
			levels.push(level);
			world.levels.push(level.id);
		});

		for (const kind of KINDS) {
			const ddir = join(wdir, 'docs', kind);
			if (!existsSync(ddir)) continue;
			for (const f of readdirSync(ddir).filter((f) => f.endsWith('.md')).sort()) {
				const name = basename(f, '.md');
				const p = relative(root, join(ddir, f));
				if (docs[kind].has(name)) {
					errors.push(`${p}: ${kind.slice(0, -1)} ${name} is already documented in ${docs[kind].get(name).file}`);
					continue;
				}
				const text = readFileSync(join(ddir, f), 'utf8').replace(/\r\n?/g, '\n').trim();
				const [first, ...rest] = text.split('\n');
				if (!first?.trim()) errors.push(`${p}: the first line must be a one-line summary`);
				docs[kind].set(name, {
					file: p,
					world: world.id,
					summary: (first ?? '').trim(),
					doc: rest.join('\n').trim()
				});
			}
		}
	}

	// Unique ids and names.
	const dup = (arr, what) => {
		const seen = new Map();
		for (const [k, where] of arr) {
			if (seen.has(k)) errors.push(`duplicate ${what} ${k} (${seen.get(k)} and ${where})`);
			else seen.set(k, where);
		}
	};
	dup(worlds.map((w) => [w.id, w.dir]), 'world id');
	dup(levels.map((l) => [l.id, l.file]), 'level id');
	dup(levels.map((l) => [l.theorem.name, l.file]), 'theorem name');
	// A gym set may use everything the story teaches: it reaches every story world.
	for (const w of worlds)
		if (w.kind === 'gym') {
			const listed = new Set(ALL_EDGE_FIELDS.flatMap((f) => w[f].map((e) => e.id)));
			for (const o of worlds) if (o.kind !== 'gym' && !listed.has(o.id)) w.useful.push({ id: o.id, reason: 'gym: everything from the story' });
		}
	for (const w of worlds)
		for (const f of ALL_EDGE_FIELDS)
			for (const e of w[f]) if (worlds.find((o) => o.id === e.id)?.kind === 'gym') errors.push(`${w.dir}/world.yaml: ${f} ${e.id}: nothing may depend on a gym set`);
	const worldById = new Map(worlds.map((w) => [w.id, w]));
	const levelById = new Map(levels.map((l) => [l.id, l]));

	// World graph: edges to known worlds, no cycles.
	for (const w of worlds) {
		const seen = new Set();
		for (const kind of ALL_EDGE_FIELDS)
			for (const e of w[kind]) {
				if (!worldById.has(e.id)) errors.push(`${w.dir}/world.yaml: ${kind} names unknown world ${e.id}`);
				if (e.id === w.id) errors.push(`${w.dir}/world.yaml: a world cannot depend on itself`);
				if (seen.has(e.id)) errors.push(`${w.dir}/world.yaml: ${e.id} listed twice`);
				seen.add(e.id);
			}
	}
	const prereqs = (w, kinds = ALL_EDGE_FIELDS) =>
		kinds.flatMap((k) => w[k].map((e) => e.id)).filter((id) => worldById.has(id) && id !== w.id);
	// Topological order (prerequisites first; ties by directory order). Cycles fail.
	const order = [];
	{
		const state = new Map();
		const visit = (id, stack) => {
			if (state.get(id) === 2) return;
			if (state.get(id) === 1) {
				errors.push(`world dependency cycle: ${[...stack.slice(stack.indexOf(id)), id].join(' -> ')}`);
				return;
			}
			state.set(id, 1);
			for (const d of prereqs(worldById.get(id))) visit(d, [...stack, id]);
			state.set(id, 2);
			order.push(id);
		};
		for (const w of worlds) visit(w.id, []);
	}
	const reach = new Map(); // world id -> Set of worlds reachable via edges of any kind
	const reachVia = (id, kinds, memo) => {
		if (memo.has(id)) return memo.get(id);
		memo.set(id, new Set());
		const s = new Set();
		for (const d of prereqs(worldById.get(id), kinds)) {
			s.add(d);
			for (const x of reachVia(d, kinds, memo)) s.add(x);
		}
		memo.set(id, s);
		return s;
	};
	for (const w of worlds) reach.set(w.id, reachVia(w.id, ALL_EDGE_FIELDS, reach));
	// Per strength: reachability through edges at least that strong.
	const reachAtLeast = EDGE_FIELDS.map((_, k) => {
		const kinds = ALL_EDGE_FIELDS.slice(0, k + 1);
		const memo = new Map();
		for (const w of worlds) reachVia(w.id, kinds, memo);
		return { kinds, memo };
	});

	// Inventory: who introduces what.
	const rank = new Map(order.map((id, i) => [id, i]));
	const levelsInOrder = [...levels].sort(
		(a, b) => (rank.get(a.world) ?? 0) - (rank.get(b.world) ?? 0) || a.index - b.index
	);
	const intro = { tactics: new Map(), theorems: new Map(), definitions: new Map() };
	const provided = new Map(); // theorem name -> level (provides: true)
	for (const l of levelsInOrder) {
		for (const kind of KINDS)
			for (const n of l[`new_${kind}`]) {
				if (intro[kind].has(n)) errors.push(`${l.file}: ${kind.slice(0, -1)} ${n} is already introduced by ${intro[kind].get(n).id}`);
				else intro[kind].set(n, l);
			}
		if (l.provides) {
			if (intro.theorems.has(l.theorem.name)) errors.push(`${l.file}: provided theorem ${l.theorem.name} is also a new_theorems entry`);
			provided.set(l.theorem.name, l);
		}
	}
	for (const kind of KINDS) {
		for (const [n, l] of intro[kind])
			if (!docs[kind].has(n)) errors.push(`${l.file}: ${kind.slice(0, -1)} ${n} has no doc (content/<world>/docs/${kind}/${n}.md)`);
		for (const [n, d] of docs[kind])
			if (!intro[kind].has(n) && !(kind === 'theorems' && provided.has(n)))
				warnings.push(`${d.file}: documents ${n}, which no level introduces`);
	}

	// Per level: what is available, what is used.
	const allTheorems = [...intro.theorems.keys(), ...provided.keys()];
	const available = (l, n, introducer, strict = false) => {
		if (!introducer) return false;
		if (introducer.world === l.world) return strict ? introducer.index < l.index : introducer.index <= l.index;
		return reach.get(l.world).has(introducer.world);
	};
	const edgeUse = new Map(); // `${from}>${to}` -> Set of items
	for (const l of levels) {
		const w = worldById.get(l.world);
		const opens = openedNamespaces(l.preamble);
		const stmtText = `${l.theorem.binders} : ${l.theorem.statement}`;
		const usedTactics = [...tacticWords(l.solution)].filter((t) => intro.tactics.has(t));
		const usedTheorems = [...identifierUses(`${stmtText}\n${l.solution}`, allTheorems, opens)].filter(
			(n) => n !== l.theorem.name
		);
		const usedDefs = [...identifierUses(`${stmtText}\n${l.solution}\n${l.preamble}`, [...intro.definitions.keys()], opens)];
		l.uses = { tactics: usedTactics.sort(), theorems: usedTheorems.sort(), definitions: usedDefs.sort(), concepts: conceptsIn(l.solution) };
		const check = (kind, n, introducer, strict) => {
			if (available(l, n, introducer, strict)) {
				if (introducer.world !== l.world) {
					// Credit the direct edges through which the introducing world is reached.
					for (const e of ALL_EDGE_FIELDS.flatMap((f) => w[f])) {
						if (e.id === introducer.world || reach.get(e.id)?.has(introducer.world)) {
							const key = `${e.id}>${w.id}`;
							if (!edgeUse.has(key)) edgeUse.set(key, new Map());
							edgeUse.get(key).set(n, introducer.world);
						}
					}
				}
				return;
			}
			const where =
				introducer.world === l.world
					? `a later level of this world (${introducer.id})`
					: `world ${introducer.world} (${introducer.id}), which is not behind any depends_on/recommends/useful edge of ${w.id}`;
			errors.push(`${l.file}: hidden prerequisite: uses ${kind} ${n}, introduced by ${where}`);
		};
		for (const t of usedTactics) check('tactic', t, intro.tactics.get(t));
		for (const n of usedTheorems)
			if (provided.has(n)) check('theorem', n, provided.get(n), true);
			else check('theorem', n, intro.theorems.get(n));
		for (const n of usedDefs) check('definition', n, intro.definitions.get(n));

		// Rules.
		const avail = (kind) => levelsInOrder.filter((o) => available(l, null, o)).flatMap((o) => o[`new_${kind}`]);
		for (const t of l.disabled_tactics) if (!intro.tactics.has(t)) errors.push(`${l.file}: disabled tactic ${t} is not in the inventory`);
		for (const t of l.disabled_theorems)
			if (!intro.theorems.has(t) && !provided.has(t)) errors.push(`${l.file}: disabled theorem ${t} is not in the inventory (Mathlib names go in blocked_theorems)`);
		for (const t of l.blocked_theorems)
			if (intro.theorems.has(t) || provided.has(t)) errors.push(`${l.file}: blocked theorem ${t} is in the inventory; use disabled_theorems`);
		l.allowed_tactics = [...new Set(avail('tactics'))].filter((t) => !l.disabled_tactics.includes(t));
		const unlocked = new Set(avail('theorems'));
		// Provided theorems the level's preamble already declares itself (so that the level file
		// checks on its own) are not declared again.
		const declared = [...blankCommentsAndStrings(l.preamble).matchAll(/\b(?:theorem|lemma|axiom)\s+(\S+)/g)].map((m) => m[1]);
		const inPreamble = (name) => declared.some((d) => d === name || name.endsWith('.' + d));
		l.provided_before = levelsInOrder
			.filter((o) => o.provides && o !== l && available(l, null, o, true) && !inPreamble(o.theorem.name))
			.map((o) => o.id);
		for (const id of l.provided_before) unlocked.add(levelById.get(id).theorem.name);
		for (const t of l.disabled_theorems) unlocked.delete(t);
		l.locked_theorems = [...allTheorems.filter((t) => !unlocked.has(t) && t !== l.theorem.name), ...l.blocked_theorems];
		l.hash = sha(`${l.preamble}\n${signature(l)}`).slice(0, 16);
	}

	// Worlds: completion level; edges with reasons; transitive reduction per kind.
	for (const w of worlds) {
		const bosses = w.levels.filter((id) => levelById.get(id)?.boss);
		if (bosses.length > 1) errors.push(`${w.dir}: more than one boss level (${bosses.join(', ')})`);
		w.completed_by = bosses[0] ?? w.levels[w.levels.length - 1] ?? null;
	}
	const edges = [];
	for (const w of worlds)
		for (const [field, kind] of EDGE_FIELDS)
			for (const e of w[field]) {
				if (!worldById.has(e.id)) continue;
				const use = edgeUse.get(`${e.id}>${w.id}`) ?? new Map();
				// Items from the prerequisite itself first, then from worlds reached through it.
				const items = [...use].sort((a, b) => (a[1] === e.id ? 0 : 1) - (b[1] === e.id ? 0 : 1)).map(([n]) => n);
				const direct = [...use].filter(([, x]) => x === e.id).map(([n]) => n);
				if (!direct.length && !e.reason)
					warnings.push(
						`${w.dir}/world.yaml: ${field} ${e.id}: ${w.id} uses nothing introduced in ${e.id}` +
							(items.length ? ` (only items from worlds behind it: ${items.slice(0, 5).join(', ')})` : '') +
							'; give a reason ({id: ' + e.id + ', reason: "..."}) or drop the edge'
					);
				edges.push({ from: e.id, to: w.id, kind, items: direct.length ? direct : items, reason: e.reason });
			}
	const strength = new Map(EDGE_FIELDS.map(([, kind], k) => [kind, k]));
	const reduced = edges
		.filter((e) => {
			// Redundant when another path of edges at least as strong leads from `to` to `from`.
			const { kinds, memo } = reachAtLeast[strength.get(e.kind)];
			const w = worldById.get(e.to);
			const others = kinds.flatMap((f) => w[f].map((x) => [x.id, f])).filter(([id, f]) => !(id === e.from && EDGE_FIELDS.find(([ff]) => ff === f)[1] === e.kind));
			return !others.some(([d]) => d === e.from || memo.get(d)?.has(e.from));
		})
		.map(({ from, to, kind }) => ({ from, to, kind }));

	// Inventory items. `signature` (theorems, definitions) is filled in by addSignatures().
	const kindName = { tactics: 'tactic', theorems: 'theorem', definitions: 'definition' };
	const category = (kind, name, l) => {
		if (kind === 'theorems') {
			const i = name.lastIndexOf('.');
			return i > 0 ? name.slice(0, i) : worldById.get(l.world).title;
		}
		return worldById.get(l.world).title;
	};
	const inventory = {};
	for (const kind of KINDS) {
		inventory[kind] = [...intro[kind]].map(([name, l]) => {
			const d = docs[kind].get(name);
			return {
				name,
				kind: kindName[kind],
				category: category(kind, name, l),
				introducedIn: { world: l.world, level: l.id },
				signature: null,
				summary: d?.summary ?? '',
				doc: d?.doc ?? ''
			};
		});
	}
	for (const [name, l] of provided) {
		const d = docs.theorems.get(name);
		inventory.theorems.push({
			name,
			kind: 'theorem',
			category: worldById.get(l.world).title,
			introducedIn: { world: l.world, level: l.id },
			provenIn: { world: l.world, level: l.id },
			signature: signature(l),
			summary: d?.summary ?? (l.description.split('\n')[0] || name),
			doc: d?.doc ?? l.description
		});
	}

	// Per level: the state of the inventory (anything not listed is locked).
	for (const l of levels) {
		const lockedTh = new Set(l.locked_theorems);
		const unlockedTh = new Set(allTheorems.filter((t) => !lockedTh.has(t)));
		const newTh = new Set([...l.new_theorems]);
		l.inventory = {
			tactics: {
				new: l.new_tactics.filter((t) => !l.disabled_tactics.includes(t)),
				disabled: l.disabled_tactics,
				available: l.allowed_tactics.filter((t) => !l.new_tactics.includes(t))
			},
			theorems: {
				new: [...newTh].filter((t) => !l.disabled_theorems.includes(t)),
				disabled: l.disabled_theorems,
				available: [...unlockedTh].filter((t) => !newTh.has(t) && t !== l.theorem.name)
			},
			definitions: {
				new: l.new_definitions,
				disabled: [],
				available: [...intro.definitions]
					.filter(([n, o]) => available(l, n, o) && !l.new_definitions.includes(n))
					.map(([n]) => n)
			}
		};
	}

	// Glossary. A definition's card in level text is the **Definition.** paragraph of the level that
	// introduces it (with the code or display maths that paragraph leads into), and the words it puts
	// in italics are the terms that open the card. A level that introduces several definitions gives
	// each the terms that name it.
	// A term belongs to the first definition that claims it ("union" is the union of two sets, not
	// the indexed union), and words that are common in prose ("even though") are never terms.
	const PROSE = new Set(['even']);
	const claimed = new Set();
	const place = new Map(levelsInOrder.map((l, i) => [l.id, i]));
	const firstIntroduced = (a, b) => place.get(a.introducedIn.level) - place.get(b.introducedIn.level);
	for (const item of [...inventory.definitions].sort(firstIntroduced)) {
		const l = levelById.get(item.introducedIn.level);
		const text = definitionText(l.intro);
		if (!text) continue;
		const own = l.new_definitions.length === 1 ? () => true : (term) => namesItem(term, item.name);
		const terms = italicTerms(text).filter((term) => own(term) && !PROSE.has(term) && !claimed.has(term));
		for (const term of terms) claimed.add(term);
		if (terms.length) Object.assign(item, { definition: text, terms });
	}

	// Signature lookups for addSignatures(): the module context of each introducing level.
	// Built-in syntax with no constant behind it, which `#check` can't look up.
	const BUILTIN = { Forall: '∀ x, p x' };
	const signatureJobs = [];
	for (const kind of ['theorems', 'definitions'])
		for (const item of inventory[kind]) {
			if (item.provenIn) {
				const l = levelById.get(item.provenIn.level);
				signatureJobs.push({ item, imports: worldById.get(l.world).imports, preamble: `${l.preamble}\naxiom ${item.signature}` });
				continue;
			}
			if (kind === 'definitions' && item.name in BUILTIN) {
				item.signature = BUILTIN[item.name];
				continue;
			}
			const l = levelById.get(item.introducedIn.level);
			signatureJobs.push({ item, imports: worldById.get(l.world).imports, preamble: l.preamble });
		}

	// Concepts (tools/concepts.mjs): a story level may use one only once the level that teaches it is
	// reachable; a gym problem's `requires` lists the story levels it needs.
	// content/concepts.yaml, when present, says which level teaches each concept in this game
	// (`none`: no level does, and a gym problem that uses it gets no requirement for it).
	const conceptsFile = join(contentDir, 'concepts.yaml');
	if (existsSync(conceptsFile)) {
		const map = parseYaml(readFileSync(conceptsFile, 'utf8')) ?? {};
		for (const [k, v] of Object.entries(map)) {
			const c = CONCEPTS.find((x) => x.id === k);
			if (!c) errors.push(`content/concepts.yaml: unknown concept ${k}`);
			else c.taught = v === 'none' ? null : String(v);
		}
	}
	for (const c of CONCEPTS) if (c.taught && !levelById.has(c.taught)) errors.push(`concept ${c.id} is taught by ${c.taught}, which is no level (tools/concepts.mjs, content/concepts.yaml)`);
	const storyOrder = order.filter((id) => worldById.get(id)?.kind !== 'gym');
	for (const l of levels) {
		const gym = worldById.get(l.world)?.kind === 'gym';
		for (const c of l.uses.concepts) {
			const teacher = levelById.get(CONCEPTS.find((x) => x.id === c).taught ?? '');
			if (!gym && teacher && teacher !== l && !available(l, null, teacher, true)) warnings.push(`${l.file}: uses ${c} before ${teacher.id}, which teaches it, is reachable`);
		}
		for (const w of l.needs) if (worldById.get(w)?.kind !== 'story') errors.push(`${l.file}: needs ${w}: not a story world`);
		if (!gym && l.needs.length) errors.push(`${l.file}: needs is for gym problems`);
		l.requires = gym ? requirements(l, { levelById, worldById, intro, provided, order: storyOrder }) : [];
	}

	const game = {
		worlds: order.map((id) => {
			const w = worldById.get(id);
			return {
				id: w.id,
				dir: w.dir,
				title: w.title,
				chapter: w.chapter,
				depends_on: w.depends_on.map((e) => e.id),
				recommends: w.recommends.map((e) => e.id),
				useful: w.useful.map((e) => e.id),
				imports: w.imports,
				intro: w.intro,
				kind: w.kind,
				courses: w.courses,
				group: w.group,
				lesson: w.lesson,
				levels: w.levels,
				completed_by: w.completed_by
			};
		}),
		levels: levelsInOrder.map((l) => ({
			id: l.id,
			world: l.world,
			index: l.index,
			file: l.file,
			title: l.title,
			intro: l.intro,
			conclusion: l.conclusion,
			paper: l.paper,
			difficulty: l.difficulty,
			family: l.family,
			tags: l.tags,
			description: l.description,
			preamble: l.preamble,
			theorem: l.theorem,
			solution: l.solution,
			new_tactics: l.new_tactics,
			new_theorems: l.new_theorems,
			new_definitions: l.new_definitions,
			disabled_tactics: l.disabled_tactics,
			disabled_theorems: l.disabled_theorems,
			provides: l.provides,
			boss: l.boss,
			theorem_tab: l.theorem_tab,
			inventory: l.inventory,
			allowed_tactics: l.allowed_tactics,
			locked_theorems: l.locked_theorems,
			provided_before: l.provided_before,
			uses: l.uses,
			requires: l.requires,
			goal_form: l.goal_form || undefined,
			hash: l.hash
		})),
		inventory,
		// The map draws the story only: edges into gym sets are left out.
		graph: { order: order.filter((id) => worldById.get(id)?.kind !== 'gym'), edges: edges.filter((e) => worldById.get(e.to)?.kind !== 'gym'), reduced: reduced.filter((e) => worldById.get(e.to)?.kind !== 'gym') }
	};
	game.version = sha(JSON.stringify(game)).slice(0, 16);
	Object.defineProperty(game, 'signatureJobs', { value: signatureJobs, enumerable: false });
	return { game, errors, warnings };
}

// What a gym problem requires: for each story world, the levels a player must have solved first:
// all of them for a world in the problem's `needs`, else those up to the last level that introduces
// something the reference proof uses (a tactic, theorem, definition or concept of tools/concepts.mjs).
// [{ world, through }] in story order; through = null means the whole world.
function requirements(l, { levelById, worldById, intro, provided, order }) {
	const through = new Map();
	const need = (lv) => lv && worldById.get(lv.world)?.kind !== 'gym' && through.set(lv.world, Math.max(through.get(lv.world) ?? 0, lv.index));
	for (const t of l.uses.tactics) need(intro.tactics.get(t));
	for (const n of l.uses.theorems) need(provided.get(n) ?? intro.theorems.get(n));
	for (const n of l.uses.definitions) need(intro.definitions.get(n));
	for (const c of l.uses.concepts) need(levelById.get(CONCEPTS.find((x) => x.id === c).taught ?? ''));
	const all = new Set(l.needs);
	return order.filter((w) => all.has(w) || through.has(w)).map((w) => ({ world: w, through: all.has(w) ? null : through.get(w) }));
}

/**
 * Fills in `signature` of inventory theorems and definitions with Lean's `#check Name` output,
 * run natively (tools/check-native.sh) in the module context of the level that introduces the
 * item (world imports + that level's preamble). Results are cached in build/game/signatures.json
 * by context and name. Theorems also get a `shape` (tools/shape.lean), from which their info page
 * shows what they say and how to use them. Items that do not resolve keep `signature: null` (and give a warning).
 */
export async function addSignatures(game, { root = ROOT, jobs = 6, warnings = [] } = {}) {
	const { spawn } = await import('node:child_process');
	const cachePath = join(root, 'build', 'game', 'signatures.json');
	let cache = {};
	try {
		cache = JSON.parse(readFileSync(cachePath, 'utf8'));
	} catch {}
	const shapeSrc = readFileSync(join(ROOT, 'tools', 'shape.lean'), 'utf8');
	const apply = (item, { signature, shape }) => {
		if (!item.provenIn) item.signature = signature;
		if (item.kind === 'theorem') item.shape = shape;
	};
	const groups = new Map();
	for (const job of game.signatureJobs) {
		const ctx = sha(`${shapeSrc}\n--\n${job.imports.join('\n')}\n--\n${job.preamble}`).slice(0, 20);
		const key = `${ctx}:${job.item.name}`;
		if (key in cache) {
			apply(job.item, cache[key]);
			continue;
		}
		if (!groups.has(ctx)) groups.set(ctx, { ...job, ctx, items: [] });
		groups.get(ctx).items.push(job.item);
	}
	const dir = join(root, 'build', 'game', 'signatures');
	mkdirSync(dir, { recursive: true });
	const queue = [...groups.values()];
	const run = (g) =>
		new Promise((resolve) => {
			const head = ['import GameKit', 'import Lean', ...g.imports.map((m) => `import ${m}`), 'set_option linter.all false', shapeSrc, g.preamble, ''].join('\n');
			const firstLine = head.split('\n').length; // head ends with a newline
			const file = join(dir, `${g.ctx}.lean`);
			writeFileSync(file, head + g.items.map((it) => `#check ${it.name}\n${it.kind === 'theorem' ? `#shape ${it.name}` : ''}`).join('\n') + '\n');
			const p = spawn('sh', [join(root, 'tools', 'check-native.sh'), file], { env: { ...process.env, LEAN_ARGS: '--json' } });
			let out = '';
			p.stdout.on('data', (d) => (out += d));
			p.on('close', () => {
				const byLine = new Map();
				for (const line of out.split('\n')) {
					try {
						const m = JSON.parse(line);
						if (m.severity === 'information') byLine.set(m.pos.line, m.data.trim());
					} catch {}
				}
				g.items.forEach((it, i) => {
					let shape = null;
					try {
						shape = JSON.parse(byLine.get(firstLine + 2 * i + 1));
					} catch {}
					apply(it, (cache[`${g.ctx}:${it.name}`] = { signature: byLine.get(firstLine + 2 * i) ?? null, shape }));
				});
				resolve();
			});
		});
	await Promise.all(
		Array.from({ length: Math.min(jobs, queue.length) }, async () => {
			while (queue.length) await run(queue.shift());
		})
	);
	writeFileSync(cachePath, JSON.stringify(cache, null, '\t') + '\n');
	for (const job of game.signatureJobs)
		if (job.item.signature == null || (job.item.kind === 'theorem' && !job.item.shape))
			warnings.push(`${job.item.kind} ${job.item.name} (introduced by ${job.item.introducedIn.level}): #check found no signature`);
}

// ---------------------------------------------------------------------------------------------

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
	const quiet = process.argv.includes('--quiet');
	const { game, errors, warnings } = extract();
	if (!process.argv.includes('--no-lean')) await addSignatures(game, { warnings });
	for (const w of warnings) console.warn(`warning: ${w}`);
	for (const e of errors) console.error(`error: ${e}`);
	const out = join(ROOT, 'build', 'game');
	mkdirSync(out, { recursive: true });
	writeFileSync(join(out, 'game.json'), JSON.stringify(game) + '\n');
	const docsDir = join(out, 'docs');
	rmSync(docsDir, { recursive: true, force: true });
	mkdirSync(docsDir, { recursive: true });
	for (const l of game.levels) {
		try {
			writeFileSync(join(docsDir, `${l.id}.lean`), buildLevelDocument(game, l.id, '').text);
		} catch (e) {
			errors.push(`${l.file}: ${e.message}`);
		}
	}
	if (!quiet)
		console.log(
			`${game.worlds.length} worlds, ${game.levels.length} levels, ` +
				`${KINDS.map((k) => `${game.inventory[k].length} ${k}`).join(', ')} -> build/game/game.json` +
				(errors.length ? ` (${errors.length} errors)` : '')
		);
	process.exit(errors.length ? 1 : 0);
}

// The **Definition.** paragraph of a level intro, without its label; one that ends in a colon keeps
// the block it introduces.
function definitionText(intro) {
	const m = /^\*\*Definition[^*]*\*\*[ \t]*/m.exec(intro ?? '');
	if (!m) return '';
	const rest = intro.slice(m.index + m[0].length);
	const end = rest.search(/\n[ \t]*\n/);
	const para = (end < 0 ? rest : rest.slice(0, end)).trim();
	if (!para.endsWith(':') || end < 0) return para;
	const after = rest.slice(end).replace(/^\s*\n/, '');
	const fence = /^(```+|~~~+)/.exec(after);
	const block = fence ? after.slice(0, after.indexOf(fence[1], fence[1].length) + fence[1].length) : after.split(/\n[ \t]*\n/)[0];
	return `${para}\n\n${block.trim()}`;
}

// The words a paragraph puts in *italics* (not **bold**, not inside code), maths left out.
function italicTerms(text) {
	const plain = text.replace(/```[\s\S]*?```|`[^`]*`/g, '');
	const out = [];
	for (const m of plain.matchAll(/(?<![*\w])\*(?!\*)([^*\n]+?)\*(?![*\w])/g)) {
		const term = m[1].replace(/\$[^$]*\$/g, '').replace(/\s+/g, ' ').trim().toLowerCase();
		if (term && !out.includes(term)) out.push(term);
	}
	return out;
}

// Whether a term names a definition: "odd" names Odd, "surjective" names Function.Surjective.
function namesItem(term, name) {
	const last = name.slice(name.lastIndexOf('.') + 1).toLowerCase();
	return term.includes(last) || last.includes(term.replace(/ /g, ''));
}
