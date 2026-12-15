#!/usr/bin/env node
// Checks the worked examples of the info pages (```example fences in content/*/docs/**/*.md) with
// native Lean. A fence is `goal --- tactics --- result`: the goal as Lean shows it (hypotheses, then ⊢),
// and the goals left afterwards, separated by blank lines, or `done`. The result may leave out
// hypotheses, but every line it shows must be there, and the numbers of goals must agree.
import { spawnSync } from 'node:child_process';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { extract } from './extract.mjs';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
const { game } = extract(ROOT);
const norm = (s) => s.replace(/\s+/g, ' ').trim();
const found = [];
for (const kind of ['tactics', 'theorems', 'definitions'])
	for (const item of Object.values(game.inventory[kind]))
		for (const m of (item.doc ?? '').matchAll(/^```example\n([\s\S]*?)\n```/gm)) found.push({ name: item.name, parts: m[1].split(/\n---\n/) });

const imports = [...new Set(game.worlds.flatMap((w) => w.imports ?? []))];
let src = ['GameKit', ...imports].map((i) => `import ${i}`).join('\n') + '\n\nset_option format.width 1000\nset_option linter.all false\n';
const problems = [];
for (const e of found) {
	if (e.parts.length !== 3) {
		problems.push(`${e.name}: needs goal --- tactics --- result`);
		continue;
	}
	const lines = e.parts[0].split('\n');
	const goal = lines.findIndex((l) => l.startsWith('⊢'));
	const binders = lines.slice(0, goal).map((l) => `(${l})`).join(' ');
	src += `\nexample ${binders} : ${lines.slice(goal).join(' ').slice(1)} := by\n`;
	e.from = src.split('\n').length;
	src += e.parts[1].replace(/^/gm, '  ') + '\n  trace_state\n  all_goals sorry\n';
	e.to = src.split('\n').length;
}
mkdirSync(join(ROOT, 'build', 'check'), { recursive: true });
const file = join(ROOT, 'build', 'check', 'docs.lean');
writeFileSync(file, src);
const run = spawnSync('sh', [join(ROOT, 'tools', 'check-native.sh'), file], { env: { ...process.env, LEAN_ARGS: '--json' }, encoding: 'utf8', maxBuffer: 1 << 28 });
const msgs = run.stdout.split('\n').filter(Boolean).map((l) => {
	try {
		return JSON.parse(l);
	} catch {
		return { severity: 'error', pos: { line: 0 }, data: l };
	}
});
if (run.stderr.trim()) problems.push(run.stderr.trim());
for (const m of msgs) if (m.severity === 'error') problems.push(`${found.find((e) => m.pos.line >= e.from - 2 && m.pos.line <= e.to)?.name ?? `line ${m.pos.line}`}: ${m.data}`);
const blocks = (s) => s.trim().split(/\n\s*\n/).map((b) => b.split('\n').map(norm).filter((l) => l && !l.startsWith('case ')));
for (const e of found) {
	const state = msgs.find((m) => m.severity === 'information' && m.pos.line >= e.from && m.pos.line < e.to && !String(m.data).startsWith('['))?.data;
	if (state === undefined) {
		problems.push(`${e.name}: no state reported`);
		continue;
	}
	const got = /^\s*(no goals)?\s*$/.test(state) ? [] : blocks(state);
	const want = e.parts[2].trim() === 'done' ? [] : blocks(e.parts[2]);
	if (got.length !== want.length || want.some((b, i) => b.some((l) => !got[i].includes(l)))) problems.push(`${e.name}: result differs; Lean gives\n${state || 'no goals'}\n`);
}
for (const p of problems) console.log(p);
console.log(`${found.length} examples, ${problems.length} problems`);
process.exit(problems.length ? 1 : 0);
