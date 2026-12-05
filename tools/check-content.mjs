#!/usr/bin/env node
// Checks every level natively (Lean 4.34.1 + Mathlib + GameKit, via tools/check-native.sh):
//   (a) the level file as written, with the level's computed rules (`#game_tactics`,
//       `#game_locked`, and axioms for the `provides` theorems it may use) inserted before the
//       exercise: no errors, so the sample solution passes and respects the rules;
//   (b) the browser document with the sample solution as the player's proof: no errors or
//       warnings, `[solved]`, and every `hint` of the sample solution shown at some step;
//   (c) the browser document with `sorry`: only the "declaration uses `sorry`" warning, no
//       `[solved]`.
// Usage: node tools/check-content.mjs [-j N] [--keep] [world-or-level-id ...]
//   ids filter the levels (a world id selects all its levels); -j sets the number of parallel
//   Lean processes (default 6). Files go to build/check/<level id>/. Exit status 1 on failure
//   (including content validation errors from tools/extract.mjs).

import { spawn, spawnSync } from 'node:child_process';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { blankCommentsAndStrings, extract } from './extract.mjs';
import { buildLevelDocument, signature } from './level-doc.mjs';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
const NATIVE = join(ROOT, 'tools', 'check-native.sh');

const args = process.argv.slice(2);
let jobs = 6;
const filters = [];
for (let i = 0; i < args.length; i++) {
	if (args[i] === '-j') jobs = Math.max(1, Math.min(6, Number(args[++i]) || 6));
	else filters.push(args[i]);
}

const { game, errors: contentErrors, warnings } = extract(ROOT);
for (const w of warnings) console.warn(`warning: ${w}`);
for (const e of contentErrors) console.error(`content error: ${e}`);

const levels = game.levels.filter(
	(l) => !filters.length || filters.includes(l.id) || filters.includes(l.world)
);
if (filters.length && !levels.length) {
	console.error(`no level matches ${filters.join(' ')}`);
	process.exit(1);
}

// Build GameKit once, before the parallel checks.
const build = spawnSync('sh', [NATIVE], { stdio: 'inherit' });
if (build.status !== 0) process.exit(1);

function runLean(file) {
	return new Promise((resolve) => {
		const p = spawn('sh', [NATIVE, file], { env: { ...process.env, LEAN_ARGS: '--json' } });
		let out = '';
		let err = '';
		p.stdout.on('data', (d) => (out += d));
		p.stderr.on('data', (d) => (err += d));
		p.on('close', (code) => {
			const msgs = [];
			for (const line of out.split('\n')) {
				if (!line.trim()) continue;
				try {
					msgs.push(JSON.parse(line));
				} catch {
					msgs.push({ severity: 'error', pos: { line: 0, column: 0 }, data: line });
				}
			}
			if (err.trim()) msgs.push({ severity: 'error', pos: { line: 0, column: 0 }, data: err.trim() });
			resolve({ code, msgs });
		});
	});
}

const fmt = (m) => `${m.pos?.line ?? 0}:${m.pos?.column ?? 0} ${m.severity}: ${String(m.data).split('\n')[0]}`;
const isSorryWarning = (m) => m.severity === 'warning' && /declaration uses [`']sorry/.test(m.data);
const isGame = (m) => m.severity === 'information' && (String(m.data).startsWith('[hints] ') || m.data === '[solved]');

/** The level file with the computed rules inserted before the exercise (and its docstring). */
function withRules(level) {
	const src = readFileSync(join(ROOT, level.file), 'utf8');
	const clean = blankCommentsAndStrings(src);
	const thms = [...clean.matchAll(/^theorem\s/gm)];
	let at = thms[thms.length - 1].index;
	const docStart = src.lastIndexOf('/--', at);
	const doc = docStart < 0 ? null : src.slice(docStart, at).match(/^\/--[\s\S]*?-\/\s*$/);
	if (doc) at -= doc[0].length;
	const axioms = level.provided_before.map((id) => `#game_provided axiom ${signature(game.levels.find((l) => l.id === id))}`);
	const rules = [
		...axioms,
		`#game_tactics ${level.allowed_tactics.map((t) => (/^[A-Za-z_][\w']*$/.test(t) ? t : JSON.stringify(t))).join(' ')}`,
		`#game_locked ${level.locked_theorems.join(' ')}`
	].join('\n');
	return `${src.slice(0, at)}${rules}\n\n${src.slice(at)}`;
}

async function checkLevel(level) {
	const dir = join(ROOT, 'build', 'check', level.id);
	mkdirSync(dir, { recursive: true });
	const files = {
		a: join(dir, 'level.lean'),
		b: join(dir, 'sample.lean'),
		c: join(dir, 'sorry.lean')
	};
	writeFileSync(files.a, withRules(level));
	const docB = buildLevelDocument(game, level.id, level.solution);
	writeFileSync(files.b, docB.text);
	writeFileSync(files.c, buildLevelDocument(game, level.id, '').text);
	const [a, b, c] = await Promise.all([runLean(files.a), runLean(files.b), runLean(files.c)]);
	const problems = [];
	const notes = [];

	// (a)
	for (const m of a.msgs) {
		if (m.severity === 'error') problems.push(`(a) level file: ${fmt(m)}`);
		else if (m.severity === 'warning') notes.push(`(a) ${fmt(m)}`);
	}
	// (b)
	for (const m of b.msgs) if (!isGame(m) && m.severity !== 'information') problems.push(`(b) sample as player: ${fmt(m)}`);
	if (!b.msgs.some((m) => m.data === '[solved]')) problems.push('(b) sample as player: no [solved]');
	const nHints = (blankCommentsAndStrings(level.solution).match(/(^|[\s·;(])hint\b/g) ?? []).length;
	const shown = new Set();
	let steps = 0;
	for (const m of b.msgs)
		if (String(m.data).startsWith('[hints] ')) {
			steps++;
			for (const h of JSON.parse(m.data.slice(8))) shown.add(h.id);
		}
	if (!steps) problems.push('(b) sample as player: no [hints] messages');
	const missing = [...Array(nHints).keys()].filter((i) => !shown.has(i));
	if (missing.length) problems.push(`(b) sample as player: hint(s) ${missing.join(', ')} (0-based, in order) never shown`);
	if (nHints === 0) notes.push('the sample solution has no hints');
	// (c)
	const sorryW = c.msgs.filter(isSorryWarning);
	for (const m of c.msgs) if (!isGame(m) && !isSorryWarning(m)) problems.push(`(c) sorry: ${fmt(m)}`);
	if (sorryW.length !== 1) problems.push(`(c) sorry: expected one "declaration uses sorry" warning, got ${sorryW.length}`);
	if (c.msgs.some((m) => m.data === '[solved]')) problems.push('(c) sorry: [solved] reported');

	return { level, problems, notes, hints: `${shown.size}/${nHints} hints` };
}

const queue = [...levels];
const results = [];
const t0 = Date.now();
// Each level runs its three files at once, so `jobs` processes = jobs/3 levels at a time.
const workers = Math.max(1, Math.floor(jobs / 3));
await Promise.all(
	Array.from({ length: workers }, async () => {
		while (queue.length) {
			const level = queue.shift();
			const r = await checkLevel(level);
			results.push(r);
			const mark = r.problems.length ? 'FAIL' : 'ok  ';
			console.log(`${mark} ${level.id.padEnd(40)} ${r.hints}`);
			for (const p of r.problems) console.log(`       ${p}`);
			for (const n of r.notes) console.log(`       note: ${n}`);
		}
	})
);
const failed = results.filter((r) => r.problems.length);
console.log(
	`\n${results.length - failed.length}/${results.length} levels passed in ${((Date.now() - t0) / 1000).toFixed(0)} s` +
		(contentErrors.length ? `; ${contentErrors.length} content errors` : '') +
		(failed.length ? `\nfailed: ${failed.map((r) => r.level.id).join(' ')}` : '')
);
process.exit(failed.length || contentErrors.length ? 1 : 0);
