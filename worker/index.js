// The site's Worker: static files from dist/, plus the cloud backup of a player's progress.
//
//   GET /api/progress/<code>   -> 200 { rev, data, updated } | 404
//   PUT /api/progress/<code>   body { rev, data } -> 200 { rev } | 409 { rev, data, updated }
//   POST /api/proofs           body { player, level, kind, proof } -> 204   (see web/collect.js)
//   POST /api/notes            body { player, level, rating, notes } -> 204 (see web/collect.js)
//   POST /api/events           body { player, session, events: [{ at, kind, level, data }] } -> 204
//                              (see web/telemetry.js)
//
// <code> is a random secret made by the player's browser; the database keys rows by its SHA-256,
// so the codes themselves are never stored. `rev` makes writes compare-and-set: a browser whose copy
// is out of date gets the stored one back (409), merges, and writes again.

const CODE = /^[A-Za-z0-9_-]{24,64}$/;
const MAX_BYTES = 2 * 1024 * 1024;

const json = (body, status = 200) =>
	new Response(JSON.stringify(body), { status, headers: { 'content-type': 'application/json', 'cache-control': 'no-store' } });

async function rowId(code) {
	const digest = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(code));
	return [...new Uint8Array(digest)].map((b) => b.toString(16).padStart(2, '0')).join('');
}

async function progress(request, env, code) {
	if (!CODE.test(code)) return json({ error: 'bad code' }, 400);
	const id = await rowId(code);
	if (request.method === 'GET') {
		const row = await env.DB.prepare('SELECT rev, data, updated FROM progress WHERE id = ?').bind(id).first();
		if (!row) return json({ error: 'not found' }, 404);
		return json({ rev: row.rev, data: JSON.parse(row.data), updated: row.updated });
	}
	if (request.method === 'PUT') {
		const text = await request.text();
		if (text.length > MAX_BYTES) return json({ error: 'too large' }, 413);
		let body;
		try {
			body = JSON.parse(text);
		} catch {
			return json({ error: 'not json' }, 400);
		}
		const { rev, data } = body ?? {};
		if (!Number.isInteger(rev) || rev < 0 || !data || typeof data !== 'object' || typeof data.levels !== 'object') return json({ error: 'bad body' }, 400);
		const stored = JSON.stringify(data);
		const now = Date.now();
		const res =
			rev === 0
				? await env.DB.prepare('INSERT INTO progress (id, rev, data, updated) VALUES (?, 1, ?, ?) ON CONFLICT (id) DO NOTHING').bind(id, stored, now).run()
				: await env.DB.prepare('UPDATE progress SET rev = rev + 1, data = ?, updated = ? WHERE id = ? AND rev = ?').bind(stored, now, id, rev).run();
		if (res.meta.changes === 1) return json({ rev: rev + 1 });
		const row = await env.DB.prepare('SELECT rev, data, updated FROM progress WHERE id = ?').bind(id).first();
		if (!row) return json({ error: 'not found' }, 404);
		return json({ rev: row.rev, data: JSON.parse(row.data), updated: row.updated }, 409);
	}
	return json({ error: 'method not allowed' }, 405);
}

// A proof a player wrote: kept once per player, level, kind and text.
const PLAYER = /^[A-Za-z0-9]{16,40}$/;
const LEVEL = /^[A-Za-z0-9._-]{1,100}$/;
async function proofs(request, env) {
	if (request.method !== 'POST') return json({ error: 'method not allowed' }, 405);
	const text = await request.text();
	if (text.length > 64 * 1024) return json({ error: 'too large' }, 413);
	let body;
	try {
		body = JSON.parse(text);
	} catch {
		return json({ error: 'not json' }, 400);
	}
	const { player, level, kind, proof } = body ?? {};
	if (!PLAYER.test(player ?? '') || !LEVEL.test(level ?? '') || !['solved', 'attempt'].includes(kind) || typeof proof !== 'string' || !proof.trim() || proof.length > 32 * 1024)
		return json({ error: 'bad body' }, 400);
	const digest = await rowId(proof);
	await env.DB.prepare('INSERT OR IGNORE INTO proofs (player, level, kind, proof, digest, at) VALUES (?, ?, ?, ?, ?, ?)').bind(player, level, kind, proof, digest, Date.now()).run();
	return new Response(null, { status: 204 });
}

async function notes(request, env) {
	if (request.method !== 'POST') return json({ error: 'method not allowed' }, 405);
	const text = await request.text();
	if (text.length > 64 * 1024) return json({ error: 'too large' }, 413);
	let body;
	try {
		body = JSON.parse(text);
	} catch {
		return json({ error: 'not json' }, 400);
	}
	const { player, level, rating = null, notes = '' } = body ?? {};
	if (!PLAYER.test(player ?? '') || !LEVEL.test(level ?? '') || !(rating === null || (Number.isInteger(rating) && rating >= 1 && rating <= 10)) || typeof notes !== 'string' || notes.length > 32 * 1024)
		return json({ error: 'bad body' }, 400);
	await env.DB.prepare('INSERT INTO notes (player, level, rating, notes, at) VALUES (?, ?, ?, ?, ?) ON CONFLICT (player, level) DO UPDATE SET rating = excluded.rating, notes = excluded.notes, at = excluded.at')
		.bind(player, level, rating, notes, Date.now())
		.run();
	return new Response(null, { status: 204 });
}

// How the game is played (web/telemetry.js): a batch of events from one page load.
const SESSION = /^[a-z0-9]{8,32}$/;
const KIND = /^[a-z]{1,20}$/;
async function events(request, env) {
	if (request.method !== 'POST') return json({ error: 'method not allowed' }, 405);
	const text = await request.text();
	if (text.length > 128 * 1024) return json({ error: 'too large' }, 413);
	let body;
	try {
		body = JSON.parse(text);
	} catch {
		return json({ error: 'not json' }, 400);
	}
	const { player, session, events: list } = body ?? {};
	if (!PLAYER.test(player ?? '') || !SESSION.test(session ?? '') || !Array.isArray(list) || !list.length || list.length > 200) return json({ error: 'bad body' }, 400);
	const now = Date.now();
	const country = request.cf?.country ?? null;
	const rows = [];
	for (const e of list) {
		if (!e || !KIND.test(e.kind ?? '') || !(e.level == null || LEVEL.test(e.level))) continue;
		const data = JSON.stringify(e.data ?? {});
		if (data.length > 24 * 1024) continue;
		// The browser's clock, unless it is far off.
		const at = Number.isFinite(e.at) && Math.abs(e.at - now) < 864e5 ? Math.round(e.at) : now;
		rows.push(env.DB.prepare('INSERT INTO events (player, session, at, kind, level, data, country) VALUES (?, ?, ?, ?, ?, ?, ?)').bind(player, session, at, e.kind, e.level ?? null, data, e.kind === 'session' ? country : null));
	}
	if (rows.length) await env.DB.batch(rows);
	return new Response(null, { status: 204 });
}

export default {
	async fetch(request, env) {
		const url = new URL(request.url);
		const m = url.pathname.match(/^\/api\/progress\/([^/]+)$/);
		if (m) {
			try {
				return await progress(request, env, m[1]);
			} catch (e) {
				return json({ error: 'server error' }, 500);
			}
		}
		if (url.pathname === '/api/proofs') {
			try {
				return await proofs(request, env);
			} catch (e) {
				return json({ error: 'server error' }, 500);
			}
		}
		if (url.pathname === '/api/notes') {
			try {
				return await notes(request, env);
			} catch (e) {
				return json({ error: 'server error' }, 500);
			}
		}
		if (url.pathname === '/api/events') {
			try {
				return await events(request, env);
			} catch (e) {
				return json({ error: 'server error' }, 500);
			}
		}
		if (url.pathname.startsWith('/api/')) return json({ error: 'not found' }, 404);
		const res = await env.ASSETS.fetch(request);
		// A hashed script, style or Lean file that does not exist (a page from before a deploy, or the
		// seconds while one spreads) must not get the single-page fallback: that HTML would be cached
		// as the file for a year (these paths are immutable).
		if (url.pathname !== '/' && /\.(m?js|css|wasm|gz|json)$/.test(url.pathname) && (res.headers.get('content-type') ?? '').startsWith('text/html'))
			return new Response('not found', { status: 404, headers: { 'content-type': 'text/plain', 'cache-control': 'no-store' } });
		return res;
	}
};
