#!/usr/bin/env node
// Reads the proofs players have written (table `proofs` in the D1 database, see web/collect.js).
//
//   node tools/proofs.mjs                  levels with proofs: players, solved, attempts
//   node tools/proofs.mjs <level> [...]    the proofs of those levels, newest first
//   node tools/proofs.mjs --html out.html  every proof in one page, grouped by level
//   --local                                the local dev database instead of the deployed one
//   --since=7d                             only the last 7 days (also 12h, 30m)
//
// Uses wrangler with your local login (the same as `npm run deploy`).
import { execFileSync } from 'node:child_process';
import { writeFileSync } from 'node:fs';

const args = process.argv.slice(2);
const flag = (name) => args.find((a) => a === `--${name}` || a.startsWith(`--${name}=`));
const value = (name) => flag(name)?.split('=')[1] ?? args[args.indexOf(`--${name}`) + 1];
const htmlOut = flag('html') ? value('html') : null;
const levels = args.filter((a, i) => !a.startsWith('--') && args[i - 1] !== '--html');
const since = (() => {
	const m = value('since')?.match(/^(\d+)([dhm])$/);
	return m ? Date.now() - Number(m[1]) * { d: 864e5, h: 36e5, m: 6e4 }[m[2]] : 0;
})();

function query(sql) {
	const out = execFileSync('npx', ['wrangler', 'd1', 'execute', 'infdesc-progress', flag('local') ? '--local' : '--remote', '--json', '--command', sql], {
		encoding: 'utf8',
		maxBuffer: 1 << 30,
		stdio: ['ignore', 'pipe', 'inherit']
	});
	return JSON.parse(out)[0].results;
}
const q = (s) => `'${String(s).replace(/'/g, "''")}'`;
const when = (ms) => new Date(ms).toISOString().replace('T', ' ').slice(0, 16);

if (!htmlOut && !levels.length) {
	const rows = query(
		`SELECT level, COUNT(DISTINCT player) AS players, SUM(kind = 'solved') AS solved, SUM(kind = 'attempt') AS attempts, MAX(at) AS last FROM proofs WHERE at >= ${since} GROUP BY level ORDER BY last DESC`
	);
	if (!rows.length) console.log('No proofs yet.');
	for (const r of rows) console.log(`${r.level.padEnd(44)} ${String(r.players).padStart(4)} players ${String(r.solved).padStart(5)} solved ${String(r.attempts).padStart(5)} attempts   last ${when(r.last)}`);
	process.exit(0);
}

const where = [`at >= ${since}`, levels.length ? `level IN (${levels.map(q).join(', ')})` : null].filter(Boolean).join(' AND ');
const rows = query(`SELECT level, player, kind, proof, at FROM proofs WHERE ${where} ORDER BY level, at DESC`);

if (!htmlOut) {
	for (const r of rows) console.log(`── ${r.level}  ${r.kind}  player ${r.player.slice(0, 8)}  ${when(r.at)}\n${r.proof}\n`);
	if (!rows.length) console.log('No proofs.');
	process.exit(0);
}

const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
const byLevel = Map.groupBy(rows, (r) => r.level);
const page = `<!doctype html><meta charset="utf-8"><title>Proofs</title>
<style>body{font:15px/1.5 system-ui,sans-serif;max-width:60rem;margin:2rem auto;padding:0 1rem}pre{background:#f4f1ea;padding:.6rem .8rem;white-space:pre-wrap;margin:.2rem 0 1rem}
.meta{font-size:.8rem;color:#666}.solved{color:#2d7a3a;font-weight:600}.attempt{color:#a5671b;font-weight:600}summary{cursor:pointer;font-weight:600}</style>
<h1>Proofs (${rows.length})</h1>
${[...byLevel]
	.map(
		([level, rs]) => `<details><summary>${esc(level)} — ${rs.filter((r) => r.kind === 'solved').length} solved, ${rs.filter((r) => r.kind === 'attempt').length} attempts, ${new Set(rs.map((r) => r.player)).size} players</summary>
${rs.map((r) => `<div class="meta"><span class="${r.kind}">${r.kind}</span> · player ${esc(r.player.slice(0, 8))} · ${when(r.at)}</div><pre>${esc(r.proof)}</pre>`).join('\n')}</details>`
	)
	.join('\n')}`;
writeFileSync(htmlOut, page);
console.log(`${rows.length} proofs in ${byLevel.size} levels -> ${htmlOut}`);
