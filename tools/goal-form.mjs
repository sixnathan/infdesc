#!/usr/bin/env node
// Puts a level's assumptions in its goal: the binders from the first hypothesis on become `∀`/`→`
// in the statement, and the reference proof starts with an `intro` that names them as before, so
// the rest of the proof is unchanged. The objects before the first hypothesis (types, the
// relation, the function, ...) stay binders. The player then reads the statement and introduces
// what it assumes, instead of being handed it.
//
//   node tools/goal-form.mjs [--write] [ids or world ids...]   (default: dry run, every level)
//
// Skipped: tutorial levels before `intro` is taught, levels already in that form, levels with an
// implicit or instance binder after the first hypothesis (moving it would change how later levels
// call a provided theorem). Writes `goal_form: intro …` in the front matter: web/views/level.js
// adds that line to a proof saved against the old statement.
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { extract } from './extract.mjs';

const ROOT = join(import.meta.dirname, '..');
const args = process.argv.slice(2);
const write = args.includes('--write');
const only = args.filter((a) => !a.startsWith('--'));
const { game } = extract();
const levels = game.levels.filter((l) => !only.length || only.includes(l.id) || only.includes(l.world));
const introAt = game.levels.find((l) => l.new_tactics.includes('intro'));

// Top-level binder groups of a signature's binder text: { open, names, type, text }.
function binders(text) {
	const out = [];
	let depth = 0;
	let start = -1;
	const pairs = { '(': ')', '{': '}', '[': ']', '⦃': '⦄' };
	for (let i = 0; i < text.length; i++) {
		const c = text[i];
		if (depth === 0 && pairs[c]) start = i;
		if ('({[⦃'.includes(c)) depth++;
		else if (')}]⦄'.includes(c)) {
			depth--;
			if (depth === 0 && start >= 0) {
				const inner = text.slice(start + 1, i);
				const colon = topColon(inner);
				out.push({ open: text[start], names: colon < 0 ? [] : inner.slice(0, colon).trim().split(/\s+/), type: colon < 0 ? inner.trim() : inner.slice(colon + 1).trim(), text: text.slice(start, i + 1) });
				start = -1;
			}
		} else if (depth === 0 && !/\s/.test(c)) return null; // something other than binders
	}
	return depth === 0 ? out : null;
}
function topColon(s) {
	let d = 0;
	for (let i = 0; i < s.length; i++) {
		if ('({[⦃⟨'.includes(s[i])) d++;
		else if (')}]⦄⟩'.includes(s[i])) d--;
		else if (d === 0 && s[i] === ':' && s[i + 1] !== '=') return i;
	}
	return -1;
}
// A hypothesis: named like one (h, hx, H, h₁) and not typed like an object. An object's type is a
// type (Type, Set X, ℕ, a declared type variable, ...) or a function type between such types.
const STD_TYPES = new Set(['ℕ', 'ℤ', 'ℚ', 'ℝ', 'ℂ', 'Bool', 'Prop', 'Unit', 'Empty']);
function typeNamesOf(bs) {
	const types = new Set(STD_TYPES);
	for (const b of bs) if (/^(Type|Sort)\b/.test(b.type)) b.names.forEach((n) => types.add(n));
	return types;
}
function objectType(t, types) {
	if (/^(Type|Sort|Set|Finset|List|Fin|Multiset|Measure|ProbabilityMeasure|ZMod|Matrix|Option)\b/.test(t)) return true;
	const ops = t.split(/→|×/).map((x) => x.trim().replace(/^\((.*)\)$/, '$1'));
	return ops.every((o) => types.has(o) || /^(Set|Finset|List|Fin|ZMod|Option)\b/.test(o) || (types.has(o.split(/\s+/)[0]) && !/[=<>≤≥∣∈↔∧∨¬]/.test(o)));
}
let TYPES = new Set(STD_TYPES);
const isHyp = (b) => b.open === '(' && b.names.length && b.names.every((n) => /^(h|H)[\w₀-₉']*$/.test(n) || n === '_') && !objectType(b.type, TYPES);
// Lowest-precedence operators at depth 0 that would capture the rest of the goal or bind looser than →.
const needsParens = (t) => {
	let d = 0;
	for (let i = 0; i < t.length; i++) {
		const c = t[i];
		if ('({[⦃⟨'.includes(c)) d++;
		else if (')}]⦄⟩'.includes(c)) d--;
		else if (d === 0 && ('→↔,'.includes(c) || /^(∀|∃|fun\b|λ)/.test(t.slice(i)))) return true;
	}
	return false;
};
const wrap = (t) => (needsParens(t) ? `(${t})` : t);

const report = { changed: [], skipped: [] };
for (const l of levels) {
	if (l.world === 'tutorial' && l.index <= introAt.index) continue;
	const bs = binders(l.theorem.binders);
	if (!bs) {
		report.skipped.push(`${l.id}: binders not parsed`);
		continue;
	}
	TYPES = typeNamesOf(bs);
	const first = bs.findIndex(isHyp);
	if (first < 0) continue;
	const moved = bs.slice(first);
	if (moved.some((b) => b.open !== '(')) {
		report.skipped.push(`${l.id}: implicit or instance binder after a hypothesis`);
		continue;
	}
	const parts = moved.map((b) => (isHyp(b) ? b.names.map(() => `${wrap(b.type)} →`).join(' ') : `∀ ${b.names.length > 1 || /\s/.test(b.type) ? `(${b.names.join(' ')} : ${b.type})` : `${b.names[0]} : ${b.type}`},`));
	const stmt = l.theorem.statement.trim();
	const goal = `${parts.join(' ')} ${/^[∀∃]/.test(stmt) || !needsParens(stmt) ? stmt : `(${stmt})`}`;
	const names = moved.flatMap((b) => b.names);
	const intro = `intro ${names.join(' ')}`;
	const keep = bs.slice(0, first).map((b) => b.text).join(' ');

	const file = join(ROOT, l.file);
	let s = readFileSync(file, 'utf8');
	// The header: `theorem <name> <binders> : <statement> := by`, possibly over several lines.
	const at = s.indexOf(`theorem ${l.theorem.name}`);
	const by = s.indexOf(':= by', at);
	if (at < 0 || by < 0) {
		report.skipped.push(`${l.id}: theorem header not found`);
		continue;
	}
	const header = `theorem ${l.theorem.name}${keep ? ' ' + keep : ''} :\n    ${goal} := by`;
	const gym = game.worlds.find((w) => w.id === l.world)?.kind === 'gym';
	const hints = gym ? [`  hint (hidden := true) "Try \`${intro}\`."`] : [`  hint "What does the statement assume?"`, `  hint (hidden := true) "Try \`${intro}\`."`];
	s = s.slice(0, at) + header + '\n' + hints.join('\n') + `\n  ${intro}` + s.slice(by + ':= by'.length);
	s = s.replace(/\n---\n([\s\S]*?)\n---/, (m, fm) => `\n---\n${fm.replace(/^goal_form:.*\n?/m, '').replace(/\n+$/, '')}\ngoal_form: ${intro}\n---`);
	report.changed.push(l.id);
	if (write) writeFileSync(file, s);
	else if (report.changed.length <= 3) console.log(`--- ${l.id}\n${header}\n${hints.join('\n')}\n  ${intro}\n`);
}
console.log(`${write ? 'changed' : 'would change'} ${report.changed.length} levels; skipped ${report.skipped.length}`);
for (const x of report.skipped) console.log('  skip', x);
