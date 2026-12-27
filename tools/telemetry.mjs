#!/usr/bin/env node
// Reads how the game is played (table `events` in the D1 database, see web/telemetry.js).
//
//   node tools/telemetry.mjs                 report: players and sessions by day, browsers, Lean start
//                                            times and failures, page errors, worlds, hardest levels
//   node tools/telemetry.mjs <level> [...]   those levels in detail: times, hints, first errors
//   --out report.md                          write the report to a Markdown file
//   --json events.json                       every event (in the period) as JSON rows
//   --since=7d                               only the last 7 days (also 12h, 30m); default 30d
//   --local                                  the local dev database instead of the deployed one
//
// Uses wrangler with your local login (the same as `npm run deploy`).
import { execFileSync } from 'node:child_process';
import { writeFileSync, readFileSync, existsSync } from 'node:fs';

const ROOT = new URL('..', import.meta.url);
const DB = JSON.parse(readFileSync(new URL('wrangler.jsonc', ROOT), 'utf8').replace(/^\s*\/\/.*$/gm, '')).d1_databases[0].database_name;
const args = process.argv.slice(2);
const flag = (name) => args.find((a) => a === `--${name}` || a.startsWith(`--${name}=`));
const value = (name) => (flag(name)?.includes('=') ? flag(name).split('=')[1] : args[args.indexOf(`--${name}`) + 1]);
const out = flag('out') ? value('out') : null;
const jsonOut = flag('json') ? value('json') : null;
const levels = args.filter((a, i) => !a.startsWith('--') && !['--out', '--json'].includes(args[i - 1]));
const since = (() => {
	const m = (value('since') ?? '30d').match(/^(\d+)([dhm])$/);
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
const day = (ms) => new Date(ms).toISOString().slice(0, 10);
const when = (ms) => new Date(ms).toISOString().replace('T', ' ').slice(0, 16);
const dur = (ms) => (ms == null || Number.isNaN(ms) ? '–' : ms < 1e3 ? `${Math.round(ms)} ms` : ms < 60e3 ? `${Math.round(ms / 1e3)} s` : ms < 36e5 ? `${(ms / 6e4).toFixed(1)} min` : `${(ms / 36e5).toFixed(1)} h`);
const pct = (xs, p) => {
	if (!xs.length) return null;
	const s = [...xs].sort((a, b) => a - b);
	return s[Math.min(s.length - 1, Math.floor((p / 100) * s.length))];
};
const table = (head, rows) => (rows.length ? [`| ${head.join(' | ')} |`, `|${head.map(() => '---').join('|')}|`, ...rows.map((r) => `| ${r.map((c) => String(c ?? '–').replace(/\|/g, '\\|').replace(/\n/g, ' ')).join(' | ')} |`)].join('\n') : '_none_');

// Level order and titles from the built game data, when present.
const game = (() => {
	for (const f of ['build/game/game.json', 'build/game/site.json']) {
		const p = new URL(f, ROOT);
		if (existsSync(p)) {
			try {
				const g = JSON.parse(readFileSync(p, 'utf8'));
				return { levels: new Map((g.levels ?? []).map((l, i) => [l.id, { ...l, order: i }])), worlds: new Map((g.worlds ?? []).map((w, i) => [w.id, { ...w, order: i }])) };
			} catch {}
		}
	}
	return { levels: new Map(), worlds: new Map() };
})();
const worldOf = (id) => game.levels.get(id)?.world ?? id.split('.')[0];
const title = (id) => (game.levels.get(id)?.title ? `${id} (${game.levels.get(id).title})` : id);

const rows = query(`SELECT player, session, at, kind, level, data, country FROM events WHERE at >= ${since}${levels.length ? ` AND (level IN (${levels.map(q).join(', ')}) OR kind = 'session')` : ''} ORDER BY at`).map((r) => ({ ...r, data: JSON.parse(r.data) }));
if (jsonOut) {
	writeFileSync(jsonOut, JSON.stringify(rows, null, 1) + '\n');
	console.log(`${rows.length} events -> ${jsonOut}`);
	if (!out) process.exit(0);
}
const by = (kind) => rows.filter((r) => r.kind === kind);
const players = (rs) => new Set(rs.map((r) => r.player)).size;
const md = [];

if (levels.length) {
	for (const id of levels) {
		const visits = by('visit').filter((r) => r.level === id);
		const solved = by('solved').filter((r) => r.level === id);
		const hints = by('hint').filter((r) => r.level === id);
		const errs = new Map();
		for (const v of visits) for (const [m, n] of v.data.errors ?? []) errs.set(m, (errs.get(m) ?? 0) + n);
		md.push(`## ${title(id)}\n`);
		md.push(`- ${players(visits)} players visited (${visits.length} visits), ${players(solved)} solved it`);
		md.push(`- time to solve (active): median ${dur(pct(solved.map((r) => r.data.ms), 50))}, 90th percentile ${dur(pct(solved.map((r) => r.data.ms), 90))}`);
		md.push(`- checks to solve: median ${pct(solved.map((r) => r.data.checks), 50) ?? '–'}; hints revealed: ${hints.length} (by ${players(hints)} players)`);
		md.push(`- left without solving: ${visits.filter((v) => !v.data.solved && !v.data.before).length} visits, active ${dur(visits.filter((v) => !v.data.solved && !v.data.before).reduce((s, v) => s + v.data.ms, 0))} in all`);
		md.push(`- slowest Lean check seen: ${dur(Math.max(0, ...visits.map((v) => v.data.checkMs ?? 0)))}\n`);
		md.push('First errors (times seen):\n');
		md.push(table(['n', 'message'], [...errs].sort((a, b) => b[1] - a[1]).slice(0, 15).map(([m, n]) => [n, m])));
		md.push('\nHints asked (where the player was, and the proof or code at that moment):\n');
		for (const r of hints) {
			const d = r.data;
			const where = d.step ? `typewriter step ${d.step}` : d.line ? `line ${d.line}, column ${d.col}` : '';
			md.push(`- ${when(r.at)} \`${r.player.slice(0, 6)}\` hint ${d.n} of ${d.of}${where ? `, cursor at ${where}` : ''}${d.stepLine ? `, for the step on line ${d.stepLine}` : ''}${d.hint ? `: ${d.hint.replace(/\n/g, ' ')}` : ''}`);
			if (d.proof) md.push('\n  ```\n' + d.proof.split('\n').map((l, i) => `  ${String(i + 1).padStart(3)}${d.line === i + 1 ? '>' : ' '} ${l}`).join('\n') + '\n  ```\n');
		}
		md.push('\nSolves:\n');
		md.push(table(['when', 'player', 'time', 'visits', 'checks', 'hints'], solved.map((r) => [when(r.at), r.player.slice(0, 6), dur(r.data.ms), r.data.visits, r.data.checks, r.data.hints])));
		md.push('');
	}
} else {
	const sessions = by('session');
	md.push(`# Telemetry since ${when(since)} (${rows.length} events, ${players(rows)} players, ${sessions.length} sessions)\n`);

	md.push('## By day\n');
	const days = Map.groupBy(rows, (r) => day(r.at));
	md.push(table(['day', 'players', 'sessions', 'levels solved', 'active time on levels'], [...days].map(([d, rs]) => [d, players(rs), rs.filter((r) => r.kind === 'session').length, rs.filter((r) => r.kind === 'solved').length, dur(rs.filter((r) => r.kind === 'visit').reduce((s, r) => s + r.data.ms, 0))])));

	md.push('\n## Players\n');
	const lastSession = new Map();
	for (const s of sessions) lastSession.set(s.player, s);
	const firsts = new Map();
	for (const r of rows) if (!firsts.has(r.player)) firsts.set(r.player, r.at);
	const returning = [...Map.groupBy(sessions, (s) => s.player)].filter(([, ss]) => new Set(ss.map((s) => day(s.at))).size > 1).length;
	md.push(`- ${players(rows)} players, ${returning} came back on another day`);
	md.push(`- with the cloud backup on: ${[...lastSession.values()].filter((s) => s.data.backup).length}`);
	md.push(`- levels solved per player (latest session): median ${pct([...lastSession.values()].map((s) => s.data.solved ?? 0), 50) ?? '–'}, max ${Math.max(0, ...[...lastSession.values()].map((s) => s.data.solved ?? 0))}`);
	const count = (xs) => [...Map.groupBy(xs, (x) => x)].map(([k, v]) => [k, v.length]).sort((a, b) => b[1] - a[1]);
	md.push(`- browsers: ${count(sessions.map((s) => `${s.data.browser} on ${s.data.os}${s.data.mobile ? ' (touch)' : ''}`)).map(([k, n]) => `${k} ${n}`).join(', ') || '–'}`);
	md.push(`- countries: ${count(sessions.map((s) => s.country ?? '?')).map(([k, n]) => `${k} ${n}`).join(', ') || '–'}`);
	md.push(`- referrers: ${count(sessions.map((s) => s.data.referrer).filter(Boolean)).map(([k, n]) => `${k} ${n}`).join(', ') || '–'}`);
	md.push(`- dark theme: ${sessions.filter((s) => s.data.theme === 'dark' || (s.data.theme !== 'light' && s.data.dark)).length} of ${sessions.length}`);
	md.push(`- page ready after (median): ${dur(pct(sessions.map((s) => s.data.started).filter(Number.isFinite), 50))}`);

	md.push('\n## Lean\n');
	const lean = by('lean');
	const ready = lean.filter((r) => r.data.event === 'ready');
	const sessionOf = new Map(sessions.map((s) => [s.session, s]));
	const browserOf = (r) => sessionOf.get(r.session)?.data.browser ?? '?';
	md.push(table(['browser', 'starts', 'median', '90th pct', 'median MB'], [...Map.groupBy(ready, browserOf)].map(([b, rs]) => [b, rs.length, dur(pct(rs.map((r) => r.data.ms), 50)), dur(pct(rs.map((r) => r.data.ms), 90)), ((pct(rs.map((r) => r.data.bytes ?? 0), 50) ?? 0) / 1e6).toFixed(0)])));
	const trouble = [...lean.filter((r) => r.data.event !== 'ready' && r.data.event !== 'restarted'), ...by('leanlog')];
	md.push('\nRestarts, failures and worrying log lines:\n');
	md.push(table(['n', 'players', 'browsers', 'what'], [...Map.groupBy(trouble, (r) => `${r.kind === 'leanlog' ? 'log' : r.data.event}: ${r.data.reason ?? r.data.error ?? r.data.line ?? ''}`)].sort((a, b) => b[1].length - a[1].length).slice(0, 25).map(([k, rs]) => [rs.length, players(rs), [...new Set(rs.map(browserOf))].join(', '), k.slice(0, 200)])));

	md.push('\n## Errors in the page\n');
	md.push(table(['n', 'players', 'page', 'message', 'where'], [...Map.groupBy(by('error'), (r) => `${r.data.message}\n${r.data.where}`)].sort((a, b) => b[1].length - a[1].length).slice(0, 25).map(([, rs]) => [rs.length, players(rs), rs[0].data.page, rs[0].data.message, rs[0].data.where])));

	md.push('\n## Pages\n');
	md.push(table(['page', 'views', 'players', 'active time'], [...Map.groupBy(by('view'), (r) => r.data.page)].sort((a, b) => b[1].length - a[1].length).map(([p, rs]) => [p, rs.filter((r) => !r.data.hidden).length, players(rs), dur(rs.reduce((s, r) => s + r.data.ms, 0))])));

	// Per level: who opened it, who solved it, how long it took, and how many gave up.
	const visits = by('visit');
	const solved = by('solved');
	const stats = new Map();
	const stat = (id) => stats.get(id) ?? stats.set(id, { id, openers: new Set(), solvers: new Set(), times: [], checks: [], hints: 0, left: 0, errors: new Map() }).get(id);
	for (const v of visits) {
		const s = stat(v.level);
		s.openers.add(v.player);
		if (!v.data.solved && !v.data.before) s.left++;
		for (const [m, n] of v.data.errors ?? []) s.errors.set(m, (s.errors.get(m) ?? 0) + n);
	}
	for (const r of solved) {
		const s = stat(r.level);
		s.solvers.add(r.player);
		s.times.push(r.data.ms);
		s.checks.push(r.data.checks);
		s.hints += r.data.hints ?? 0;
	}
	const stuck = (s) => s.openers.size - [...s.openers].filter((p) => s.solvers.has(p)).length;

	md.push('\n## Worlds\n');
	const worlds = Map.groupBy([...stats.values()], (s) => worldOf(s.id));
	const worldOrder = (w) => game.worlds.get(w)?.order ?? 1e9;
	md.push(table(['world', 'players', 'solved a level', 'levels solved', 'median time per solve'], [...worlds].sort((a, b) => worldOrder(a[0]) - worldOrder(b[0])).map(([w, ss]) => [game.worlds.get(w)?.title ? `${w} (${game.worlds.get(w).title})` : w, new Set(ss.flatMap((s) => [...s.openers])).size, new Set(ss.flatMap((s) => [...s.solvers])).size, ss.reduce((n, s) => n + s.times.length, 0), dur(pct(ss.flatMap((s) => s.times), 50))])));

	md.push('\n## Levels where players get stuck\n');
	md.push('Opened but not solved (by players), then by median active time to solve.\n');
	const hard = [...stats.values()].sort((a, b) => stuck(b) - stuck(a) || (pct(b.times, 50) ?? 0) - (pct(a.times, 50) ?? 0)).slice(0, 30);
	md.push(table(['level', 'opened', 'solved', 'stuck', 'median time', 'median checks', 'hints per solve', 'top first error'], hard.map((s) => [title(s.id), s.openers.size, s.solvers.size, stuck(s), dur(pct(s.times, 50)), pct(s.checks, 50), s.times.length ? (s.hints / s.times.length).toFixed(1) : '–', [...s.errors].sort((a, b) => b[1] - a[1])[0]?.[0]])));

	md.push('\n## Most hints\n');
	md.push(table(['level', 'hints', 'players'], [...Map.groupBy(by('hint'), (r) => r.level)].sort((a, b) => b[1].length - a[1].length).slice(0, 15).map(([id, rs]) => [title(id), rs.length, players(rs)])));

	md.push('\n## Settings changed\n');
	md.push(table(['setting', 'to', 'n'], [...Map.groupBy(by('setting'), (r) => `${r.data.name}\n${JSON.stringify(r.data.value)}`)].sort((a, b) => b[1].length - a[1].length).map(([k, rs]) => [...k.split('\n'), rs.length])));
}

const text = md.join('\n') + '\n';
if (out) {
	writeFileSync(out, text);
	console.log(`report -> ${out}`);
} else console.log(text);
