#!/usr/bin/env node
// Finds levels that automation solves without the idea they are about: for each level, tries short
// proofs made only of decision procedures and simplifiers (omega, decide, simp_all, norm_num, tauto,
// linarith, ...), alone or after a few structural steps (intro, constructor, refine ⟨?_, ?_⟩,
// interval_cases), as the player, under the level's own rules: only its allowed tactics, its locked
// theorems (checked in every theorem after `#game_tactics`). Every attempt is a copy of the level's
// theorem in one Lean file per level.
// Usage: node tools/audit-automation.mjs [-j N] [--out file.json] [world-or-level-id ...]
// Prints the levels some attempt solves, with the attempts; --out writes them as JSON.

import { spawn, spawnSync } from 'node:child_process';
import { mkdirSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { extract } from './extract.mjs';
import { buildLevelDocument, signature } from './level-doc.mjs';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
const NATIVE = join(ROOT, 'tools', 'check-native.sh');

const args = process.argv.slice(2);
let jobs = 6;
let out = null;
const filters = [];
for (let i = 0; i < args.length; i++) {
	if (args[i] === '-j') jobs = Math.max(1, Number(args[++i]) || 6);
	else if (args[i] === '--out') out = args[++i];
	else filters.push(args[i]);
}

const { game } = extract(ROOT);
const levels = game.levels.filter((l) => !filters.length || filters.includes(l.id) || filters.includes(l.world));
if (spawnSync('sh', [NATIVE], { stdio: 'inherit' }).status !== 0) process.exit(1);

// Tactics that close a goal by search or calculation, without a step the player chose.
const FINISHERS = ['omega', 'decide', 'simp_all', 'simp', 'norm_num', 'tauto', 'linarith', 'nlinarith', 'positivity', 'ring'];

/** The attempts for a level: [finisher, needed tactics, proof text]. */
function attempts(level) {
	const ok = new Set(level.allowed_tactics);
	const list = [];
	// The structural steps alone, so that a finisher after one is credited only when it was needed
	// (`constructor` closes some goals by definition: `constructor <;> omega` may not need omega).
	const STRUCTURE = { constructor: 'constructor', refine: 'refine ⟨?_, ?_⟩', rfl: 'rfl' };
	for (const [t, text] of Object.entries(STRUCTURE)) if (ok.has(t)) list.push([`(${t})`, text]);
	for (const f of FINISHERS) {
		if (!ok.has(f)) continue;
		const add = (needs, text) => needs.every((t) => ok.has(t)) && list.push([f, text]);
		add([], f);
		add(['constructor'], `constructor <;> ${f}`);
		add(['refine'], `refine ⟨?_, ?_⟩ <;> ${f}`);
		add(['refine'], `refine ⟨?_, ?_, ?_⟩ <;> ${f}`);
		for (const names of ['a', 'a b', 'a b c', 'a b c d', 'a b c d e']) add(['intro'], `intro ${names}\n${f}`);
		add(['constructor', 'intro'], `constructor <;> intro a <;> ${f}`);
		add(['constructor', 'intro'], `constructor <;> intro a b <;> ${f}`);
		add(['intro', 'interval_cases'], `intro a ha\ninterval_cases a <;> ${f}`);
		add(['intro', 'interval_cases'], `intro a ha b hb h\ninterval_cases a <;> interval_cases b <;> ${f}`);
	}
	return list;
}

function runLean(file) {
	return new Promise((resolve) => {
		// Lean stops reporting after `maxErrors` errors: every failed attempt is one.
		const p = spawn('sh', [NATIVE, file], { env: { ...process.env, LEAN_ARGS: '--json -DmaxErrors=1000000' } });
		let text = '';
		p.stdout.on('data', (d) => (text += d));
		p.stderr.on('data', () => {});
		const timer = setTimeout(() => p.kill('SIGKILL'), 20 * 60 * 1000);
		p.on('close', () => {
			clearTimeout(timer);
			const msgs = [];
			for (const line of text.split('\n')) {
				try {
					if (line.trim()) msgs.push(JSON.parse(line));
				} catch {}
			}
			resolve(msgs);
		});
	});
}

async function audit(level) {
	const list = attempts(level);
	if (!list.length) return { level, solved: [] };
	const base = buildLevelDocument(game, level.id, '').text;
	// Drop the player's theorem; add one theorem per attempt, each with a modest budget.
	const head = base.slice(0, base.lastIndexOf(`theorem ${signature(level)} := by`));
	const sig = signature(level).replace(/^[^\s(:{[]+/, '');
	// One budget for the whole file (`set_option … in` would hide the theorems from GameKit's checks).
	let text = `${head}set_option maxHeartbeats 40000\n\n`;
	const starts = [];
	list.forEach(([, proof], i) => {
		starts.push(text.split('\n').length); // 1-based line of the theorem
		text += `theorem audit_${i}${sig} := by\n${proof.split('\n').map((l) => '  ' + l).join('\n')}\n\n`;
	});
	// A marker after the last attempt: without its message Lean stopped early, and the silence after
	// that point proves nothing.
	text += `#eval "audit: end of file"\n`;
	const dir = join(ROOT, 'build', 'audit');
	mkdirSync(dir, { recursive: true });
	const file = join(dir, `${level.id}.lean`);
	writeFileSync(file, text);
	const msgs = await runLean(file);
	if (!msgs.some((m) => String(m.data).includes('audit: end of file'))) return { level, solved: [], incomplete: true };
	const solved = [];
	list.forEach(([finisher, proof], i) => {
		const from = starts[i];
		const to = i + 1 < starts.length ? starts[i + 1] - 1 : Infinity;
		const mine = msgs.filter((m) => (m.pos?.line ?? 0) >= from && (m.pos?.line ?? 0) < to);
		// GameKit reports `[solved]` only for the player's theorem; for these copies, solved means no
		// error (the level's rules are checked in every theorem) and no `sorry`.
		if (!mine.some((m) => m.severity === 'error' || /sorry/.test(m.data))) solved.push({ finisher, proof });
	});
	return { level, solved };
}

const queue = [...levels];
const found = [];
let done = 0;
const t0 = Date.now();
await Promise.all(
	Array.from({ length: jobs }, async () => {
		while (queue.length) {
			const r = await audit(queue.shift());
			done++;
			if (r.incomplete) console.log(`${r.level.id.padEnd(44)} INCOMPLETE (Lean stopped early)`);
			// Drop attempts whose structural prefix solves the level by itself.
			const alone = r.solved.filter((s) => s.finisher.startsWith('(')).map((s) => s.proof);
			r.byDefinition = alone;
			r.solved = r.solved.filter((s) => !s.finisher.startsWith('(') && !alone.some((p) => s.proof.startsWith(p + ' <;>')));
			if (r.solved.length) {
				found.push(r);
				console.log(`${r.level.id.padEnd(44)} ${[...new Set(r.solved.map((s) => s.finisher))].join(' ')}   e.g. ${JSON.stringify(r.solved[0].proof)}`);
			}
			if (done % 50 === 0) console.error(`… ${done}/${levels.length} levels, ${((Date.now() - t0) / 60000).toFixed(1)} min`);
		}
	})
);
console.log(`\n${found.length}/${levels.length} levels fall to automation alone`);
if (out)
	writeFileSync(
		out,
		JSON.stringify(
			found.map((r) => ({ id: r.level.id, title: r.level.title, world: r.level.world, attempts: r.solved, byDefinition: r.byDefinition })),
			null,
			1
		)
	);
