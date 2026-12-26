#!/usr/bin/env node
// Reads the ratings and notes players give levels (table `notes` in the D1 database, see
// web/collect.js).
//
//   node tools/notes.mjs                   levels with ratings or notes: players, average rating
//   node tools/notes.mjs <level> [...]     every rating and note on those levels
//   node tools/notes.mjs --out notes.md    all of them in one Markdown file, grouped by level
//   node tools/notes.mjs --json notes.json all of them as JSON rows
//   --local                                the local dev database instead of the deployed one
//   --since=7d                             only the last 7 days (also 12h, 30m)
//
// Uses wrangler with your local login (the same as `npm run deploy`).
import { execFileSync } from 'node:child_process';
import { writeFileSync, readFileSync } from 'node:fs';

const DB = JSON.parse(readFileSync(new URL('../wrangler.jsonc', import.meta.url), 'utf8').replace(/^\s*\/\/.*$/gm, '')).d1_databases[0].database_name;
const args = process.argv.slice(2);
const flag = (name) => args.find((a) => a === `--${name}` || a.startsWith(`--${name}=`));
const value = (name) => (flag(name)?.includes('=') ? flag(name).split('=')[1] : args[args.indexOf(`--${name}`) + 1]);
const out = flag('out') ? value('out') : null;
const jsonOut = flag('json') ? value('json') : null;
const levels = args.filter((a, i) => !a.startsWith('--') && !['--out', '--json'].includes(args[i - 1]));
const since = (() => {
	const m = value('since')?.match(/^(\d+)([dhm])$/);
	return m ? Date.now() - Number(m[1]) * { d: 864e5, h: 36e5, m: 6e4 }[m[2]] : 0;
})();

function query(sql) {
	const res = execFileSync('npx', ['wrangler', 'd1', 'execute', DB, flag('local') ? '--local' : '--remote', '--json', '--command', sql], {
		encoding: 'utf8',
		maxBuffer: 1 << 30,
		stdio: ['ignore', 'pipe', 'inherit']
	});
	return JSON.parse(res)[0].results;
}
const q = (s) => `'${String(s).replace(/'/g, "''")}'`;
const when = (ms) => new Date(ms).toISOString().replace('T', ' ').slice(0, 16);
const where = `at >= ${since}${levels.length ? ` AND level IN (${levels.map(q).join(', ')})` : ''}`;

if (out || jsonOut || levels.length) {
	const rows = query(`SELECT player, level, rating, notes, at FROM notes WHERE ${where} ORDER BY level, at DESC`);
	if (jsonOut) writeFileSync(jsonOut, JSON.stringify(rows, null, 1) + '\n');
	const byLevel = Map.groupBy(rows, (r) => r.level);
	const md = [...byLevel].map(([level, rs]) => {
		const rated = rs.filter((r) => r.rating);
		const avg = rated.length ? ` · average ${(rated.reduce((s, r) => s + r.rating, 0) / rated.length).toFixed(1)}/10 (${rated.length})` : '';
		return `## ${level}${avg}\n\n` + rs.map((r) => `- ${r.rating ? `**${r.rating}/10** ` : ''}${when(r.at)} \`${r.player.slice(0, 6)}\`${r.notes.trim() ? '\n\n  ' + r.notes.trim().replace(/\n/g, '\n  ') + '\n' : ''}`).join('\n') + '\n';
	});
	if (out) writeFileSync(out, `# Ratings and notes (${rows.length}, ${when(Date.now())})\n\n` + md.join('\n'));
	if (!out && !jsonOut) console.log(md.join('\n') || 'Nothing yet.');
	else console.log(`${rows.length} rows from ${byLevel.size} levels written to ${[out, jsonOut].filter(Boolean).join(' and ')}.`);
} else {
	const rows = query(`SELECT level, COUNT(*) AS players, AVG(rating) AS avg, SUM(rating IS NOT NULL) AS rated, SUM(notes != '') AS noted, MAX(at) AS last FROM notes WHERE ${where} GROUP BY level ORDER BY last DESC`);
	if (!rows.length) console.log('No ratings or notes yet.');
	for (const r of rows) console.log(`${r.level.padEnd(44)} ${String(r.players).padStart(4)} players  ${r.avg ? r.avg.toFixed(1).padStart(4) + '/10' : '   -   '} (${r.rated} rated, ${r.noted} notes)   last ${when(r.last)}`);
}
