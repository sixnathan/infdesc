#!/usr/bin/env node
// Dev tool: looks for Mathlib lemmas that skip a level. For each level, native Lean (via
// tools/check-native.sh) runs `exact? +all` (also after `simp`) and `apply? +all` on the level's
// statement in its own context (preamble + provided axioms, no tactic rules), then re-checks every
// suggestion under the level's `#game_locked` list; `apply?` partial suggestions count as "near"
// when `refine` plus light automation closes them. Report: build/scan/results.json.
// Usage: node tools/scan-shortcuts.mjs [-j N] [-x world-or-level-id]... [--all] [world-or-level-id ...]
//   --all also prints levels whose only findings are already locked or local.

import { spawn, spawnSync } from 'node:child_process';
import { cpus } from 'node:os';
import { mkdirSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { extract } from './extract.mjs';
import { signature } from './level-doc.mjs';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
const NATIVE = join(ROOT, 'tools', 'check-native.sh');
const TIMEOUT_MS = 10 * 60 * 1000;

const args = process.argv.slice(2);
let jobs = Math.max(1, Math.floor(cpus().length / 2));
let showAll = false;
const filters = [];
const excludes = [];
for (let i = 0; i < args.length; i++) {
	if (args[i] === '-j') jobs = Math.max(1, Number(args[++i]) || jobs);
	else if (args[i] === '-x') excludes.push(args[++i]);
	else if (args[i] === '--all') showAll = true;
	else filters.push(args[i]);
}

const { game } = extract(ROOT);
const match = (l, ids) => ids.includes(l.id) || ids.includes(l.world);
const levels = game.levels.filter((l) => (!filters.length || match(l, filters)) && !match(l, excludes));
if (!levels.length) {
	console.error('no level matches');
	process.exit(1);
}
const inventory = new Set(game.inventory.theorems.map((t) => t.name));

if (spawnSync('sh', [NATIVE], { stdio: 'inherit' }).status !== 0) process.exit(1);

function runLean(file) {
	return new Promise((resolve) => {
		const p = spawn('sh', [NATIVE, file], { env: { ...process.env, LEAN_ARGS: '--json' } });
		let out = '';
		const timer = setTimeout(() => p.kill('SIGKILL'), TIMEOUT_MS);
		p.stdout.on('data', (d) => (out += d));
		p.stderr.on('data', () => {});
		p.on('close', () => {
			clearTimeout(timer);
			const msgs = [];
			for (const line of out.split('\n'))
				if (line.trim())
					try {
						msgs.push(JSON.parse(line));
					} catch {}
			resolve(msgs);
		});
	});
}

/** Shared context of a level: imports, options, preamble, provided axioms. */
function context(level) {
	const world = game.worlds.find((w) => w.id === level.world);
	const parts = [
		'import GameKit',
		...world.imports.map((m) => `import ${m}`),
		'set_option linter.all false',
		'set_option pp.fullNames true',
		'set_option pp.fieldNotation false',
		'set_option maxHeartbeats 400000',
		'set_option maxErrors 1000000'
	];
	if (level.preamble.trim()) parts.push(level.preamble.trim());
	for (const id of level.provided_before) {
		const o = game.levels.find((x) => x.id === id);
		parts.push(`#game_provided axiom ${signature(o)}`);
	}
	return parts.join('\n') + '\n';
}

/** Suggestions of `Try this` / `Try these` messages: [{tac: 'exact'|'refine', term, goals}] */
function suggestions(data) {
	const out = [];
	let cur = null;
	for (const line of String(data).split('\n')) {
		const m = line.match(/^ {2}\[apply\] (exact|refine) (.*)$/);
		if (m) {
			cur = { tac: m[1], term: m[2], goals: 0 };
			out.push(cur);
		} else if (cur && /^ {2}-- ⊢/.test(line)) cur.goals++;
		else if (cur && /^ {4,}\S/.test(line) && !/^ {2}--/.test(line)) cur.term += ' ' + line.trim();
		else if (!/^ {2}--/.test(line)) cur = null;
	}
	return out;
}

const ident = /[\p{L}_][\p{L}\p{N}_'!?.₀-₉]*/gu;
// Logic and generic combinators that `exact? +all` wraps around a proof that needs no lemma.
const CORE = new RegExp(
	'^(Or|And|Iff|Eq|Ne|Exists|ExistsUnique|Not|True|False|HEq|Function\\.mt|mt|of_eq_true|of_eq_false|eq_self|trivial|rfl|' +
		'Classical\\.(byContradiction\'?|by_contradiction|byCases|by_cases|em|not_not|choice|choice_of_byContradiction\'|propDecidable|dec\\w*)|em|Decidable|instDecidable\\w*|Nat\\.succ|Nat\\.zero|OfNat|HAdd|HMul|HSub|HDiv|HPow|LT|LE|Membership|' +
		'Set\\.mem_setOf_eq|absurd|id|congrArg|congrFun|congr|Function\\.(const|curry|uncurry|mtr|bicompr|onFun|swap|comp)|' +
		'namedPattern|cast|flip|eagerReduce|imp_intro|inline|binderNameHint|wfParam|peirce\'?|ShareCommon\\.\\w+|by_contra|' +
		'by_contradiction|by_cases|of_not_not|of_not_imp|not_of_not_imp|not_not_intro|imp_imp_imp|Equiv\\.swapCore|Aesop\\.[\\w.]+|' +
		'of_iff_true|not_of_iff_false|iff_of_true|iff_of_false|iff_true_intro|iff_false_intro|Nonempty\\.some|Fin\\.fold[lr](\\.loop)?|' +
		'Fin\\.elim0?|Nat\\.Internal\\.\\w+|Bool\\.dcond|Fact\\.elim|PLift\\.down|PULift\\.down|DerivedWanted\\.val|Trunc\\.out|' +
		'Empty\\.elim|PEmpty\\.elim|IsEmpty\\.elim|False\\.elim|' +
		'OrderDual\\.rec|Lex\\.rec|Colex\\.rec|Additive\\.rec|Multiplicative\\.rec|Nat\\.strongRecMeasure|' +
		'Exists\\.\\w+|Membership\\.mem\\.out|Set\\.mem_def|Set\\.mem_ofPred|Iff\\.\\w+|instHAdd|instHMul|Nat\\.cast|Int\\.cast|' +
		'Int\\.ofNat|NatCast\\.natCast|IntCast\\.intCast)(\\.|$)'
);

const AUTO = '| assumption | omega | (simp_all; done) | (norm_num; done) | linarith | positivity | decide | tauto';

async function scanLevel(level) {
	const dir = join(ROOT, 'build', 'scan', level.id);
	mkdirSync(dir, { recursive: true });
	const ctx = context(level);
	const sig = `${level.theorem.binders ? level.theorem.binders + ' ' : ''}: ${level.theorem.statement}`;
	const variants = { exact: 'exact? +all', simp: 'simp\n  exact? +all', apply: 'apply? +all' };
	const keys = Object.keys(variants);
	let scan = ctx;
	for (const k of keys) scan += `\nexample ${sig} := by\n  ${variants[k]}\n`;
	// Baselines without lemmas: if the goal closes by rfl/decide/assumption/tauto, lemma
	// "shortcuts" are mostly noise; if the light automation closes it, "near" results are.
	const trivialLine = scan.split('\n').length + 1;
	scan += `\nexample ${sig} := by\n  intros\n  first | rfl | decide | assumption | trivial | tauto\n`;
	const autoLine = scan.split('\n').length + 1;
	scan += `\nexample ${sig} := by\n  intros\n  first ${AUTO}\n`;
	writeFileSync(join(dir, 'scan.lean'), scan);
	const msgs = await runLean(join(dir, 'scan.lean'));
	const errorIn = (lo, hi) => msgs.some((m) => m.severity === 'error' && (m.pos?.line ?? 0) >= lo && (m.pos?.line ?? 0) < hi);
	const trivial = !errorIn(trivialLine, autoLine);
	const auto = !errorIn(autoLine, Infinity);

	// Which variant each message belongs to: by line of the `example`.
	const exampleLines = [];
	scan.split('\n').forEach((l, i) => l.startsWith('example ') && exampleLines.push(i + 1));
	const found = new Map(); // key: tactic text
	for (const m of msgs) {
		if (m.severity !== 'information') continue;
		const line = m.pos?.line ?? 0;
		let v = -1;
		for (let i = 0; i < exampleLines.length; i++) if (line >= exampleLines[i]) v = i;
		if (v < 0 || v >= keys.length) continue;
		const variant = keys[v];
		for (const s of suggestions(m.data)) {
			if (variant === 'apply' && s.tac === 'exact') continue; // same as the exact? ones
			if (s.tac === 'refine' && auto) continue;
			const prefix = variant === 'simp' ? 'simp\n  ' : '';
			const tactic =
				s.tac === 'exact'
					? `${prefix}exact ${s.term}`
					: `refine (${s.term}) <;> first ${AUTO}`;
			if (!found.has(tactic)) found.set(tactic, { variant, kind: s.tac === 'exact' ? 'closes' : 'near', term: s.term, goals: s.goals });
		}
	}
	const sugg = [...found].map(([tactic, s]) => ({ tactic, ...s }));
	if (!sugg.length) return { level, trivial, results: [] };

	// Verify under the level's locks, and resolve the identifiers to constants.
	const names = [...new Set(sugg.flatMap((s) => s.term.match(ident) ?? []).map((n) => n.replace(/^_root_\./, '')))];
	let verify = ctx + `\n#game_locked ${level.locked_theorems.join(' ')}\n`;
	verify += `\nopen Lean Elab Command in\nrun_cmd do\n  for s in [${names.map((n) => JSON.stringify(n)).join(', ')}] do\n    if (← getEnv).contains s.toName then logInfo m!"CONST {s}"\n`;
	// Theorems (not examples), so that a final command can confirm each was proved without sorry.
	const starts = [];
	sugg.forEach((s, i) => {
		starts.push(verify.split('\n').length);
		verify += `\ntheorem scan_${i} ${sig} := by\n  ${s.tactic}\n`;
	});
	const endLine = verify.split('\n').length + 1;
	verify += `\nopen Lean Elab Command in\nrun_cmd do\n  for i in [0:${sugg.length}] do\n    match (← getEnv).find? (.mkSimple s!"scan_{i}") with\n    | some (.thmInfo t) => unless t.value.hasSorry do logInfo m!"PROVED {i}"\n    | _ => pure ()\n`;
	writeFileSync(join(dir, 'verify.lean'), verify);
	const vmsgs = await runLean(join(dir, 'verify.lean'));
	const proved = new Set(vmsgs.filter((m) => String(m.data).startsWith('PROVED ')).map((m) => Number(m.data.slice(7))));
	const consts = new Set(vmsgs.filter((m) => String(m.data).startsWith('CONST ')).map((m) => m.data.slice(6)));
	const preambleNames = new Set([level.theorem.name, ...level.provided_before.map((id) => game.levels.find((x) => x.id === id).theorem.name)]);
	for (const m of level.preamble.matchAll(/\b(?:theorem|lemma|def|abbrev|axiom|instance|structure|inductive)\s+(\S+)/g)) preambleNames.add(m[1]);
	const results = sugg.map((s, i) => {
		const lo = starts[i] + 1;
		const hi = i + 1 < starts.length ? starts[i + 1] : endLine;
		const here = vmsgs.filter((m) => m.severity === 'error' && m.pos && m.pos.line >= lo && m.pos.line < hi);
		const locked = [...new Set(here.flatMap((m) => [...String(m.data).matchAll(/`([^`]+)` is locked in this level/g)].map((x) => x[1])))];
		const other = here.filter((m) => !/is locked in this level/.test(m.data));
		const status = !proved.has(i) || other.length ? 'fails' : locked.length ? 'locked' : 'allowed';
		const used = [...new Set((s.term.match(ident) ?? []).map((n) => n.replace(/^_root_\./, '')))].filter((n) => consts.has(n) && !CORE.test(n));
		const local = used.filter((n) => preambleNames.has(n) || [...preambleNames].some((p) => n.endsWith('.' + p)));
		const inv = used.filter((n) => inventory.has(n) && !local.includes(n));
		const mathlib = used.filter((n) => !local.includes(n) && !inv.includes(n));
		return { ...s, status, locked, inventory: inv, mathlib, local };
	});
	return { level, trivial, results };
}

const queue = [...levels];
const all = [];
const t0 = Date.now();
let done = 0;
await Promise.all(
	Array.from({ length: Math.min(jobs, levels.length) }, async () => {
		while (queue.length) {
			const level = queue.shift();
			const r = await scanLevel(level);
			all.push(r);
			done++;
			// Interesting: allowed, uses some non-local constant.
			const hits = r.results.filter((x) => x.status === 'allowed' && (x.mathlib.length || x.inventory.length));
			const shown = showAll ? r.results.filter((x) => x.status !== 'fails') : hits;
			process.stdout.write(`[${done}/${levels.length}] ${level.id}${hits.length ? `  ${hits.length} shortcut(s)` : ''}${r.trivial ? ' (closes without lemmas: rfl/decide/assumption/tauto)' : ''}\n`);
			for (const x of shown)
				console.log(
					`    ${x.kind.padEnd(6)} ${x.status.padEnd(7)} ${x.variant.padEnd(5)} ${x.tactic.split('\n').pop().replace(/ <;> first .*/, ' <;> auto')}` +
						(x.inventory.length ? `  [inventory: ${x.inventory.join(' ')}]` : '') +
						(x.locked.length ? `  [locked: ${x.locked.join(' ')}]` : '')
				);
		}
	})
);
all.sort((a, b) => game.levels.indexOf(a.level) - game.levels.indexOf(b.level));
const report = all.map(({ level, trivial, results }) => ({ id: level.id, file: level.file, trivial, results }));
writeFileSync(join(ROOT, 'build', 'scan', 'results.json'), JSON.stringify(report, null, 1));
const withHits = report.filter((r) => r.results.some((x) => x.status === 'allowed' && (x.mathlib.length || x.inventory.length)));
console.log(`\n${withHits.length}/${report.length} levels have allowed shortcuts (${((Date.now() - t0) / 1000).toFixed(0)} s); build/scan/results.json`);
