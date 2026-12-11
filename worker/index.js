// The site's Worker: static files from dist/, plus the cloud backup of a player's progress.
//
//   GET /api/progress/<code>   -> 200 { rev, data, updated } | 404
//   PUT /api/progress/<code>   body { rev, data } -> 200 { rev } | 409 { rev, data, updated }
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
		if (url.pathname.startsWith('/api/')) return json({ error: 'not found' }, 404);
		return env.ASSETS.fetch(request);
	}
};
