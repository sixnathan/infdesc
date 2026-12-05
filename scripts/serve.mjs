// Serves dist/ the way Cloudflare's static assets do for this site: headers from dist/_headers
// (cross-origin isolation, immutable caching) and the single-page-application fallback
// (navigations to unknown paths get index.html; other misses are 404). Cloudflare also
// redirects /x.html to /x; here both work.
// Usage: node scripts/serve.mjs   (PORT=8788 by default)
import { createServer } from 'node:http';
import { readFile, stat } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const DIST = path.join(path.dirname(path.dirname(fileURLToPath(import.meta.url))), 'dist');
const TYPES = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.mjs': 'text/javascript', '.css': 'text/css', '.json': 'application/json', '.gz': 'application/gzip', '.map': 'application/json', '.svg': 'image/svg+xml', '.png': 'image/png', '.webp': 'image/webp', '.woff': 'font/woff', '.woff2': 'font/woff2', '.ttf': 'font/ttf', '.wasm': 'application/wasm', '.txt': 'text/plain; charset=utf-8' };
const port = Number(process.env.PORT || 8788);

// _headers: a path pattern (with `*` wildcards) on its own line, then indented `Name: value` lines.
async function loadRules() {
	const rules = [];
	let text = '';
	try {
		text = await readFile(path.join(DIST, '_headers'), 'utf8');
	} catch {}
	for (const line of text.split('\n')) {
		if (!line.trim() || line.trim().startsWith('#')) continue;
		if (!/^\s/.test(line)) {
			const re = new RegExp('^' + line.trim().split('*').map((s) => s.replace(/[.+?^${}()|[\]\\]/g, '\\$&')).join('.*') + '$');
			rules.push({ re, headers: {} });
		} else if (rules.length) {
			const i = line.indexOf(':');
			rules.at(-1).headers[line.slice(0, i).trim()] = line.slice(i + 1).trim();
		}
	}
	return rules;
}

export function serve(p = port) {
	const server = createServer(async (req, res) => {
		let pathname;
		try {
			pathname = decodeURIComponent(new URL(req.url, 'http://x').pathname);
		} catch {
			return res.writeHead(400).end();
		}
		let file = path.join(DIST, pathname);
		if (!file.startsWith(DIST)) return res.writeHead(403).end();
		const rules = await loadRules();
		const headersFor = (urlPath) => {
			const h = { 'Cache-Control': 'no-cache' };
			for (const r of rules) if (r.re.test(urlPath)) Object.assign(h, r.headers);
			return h;
		};
		// Like Cloudflare's html_handling: /dev serves dev.html, /dir/ serves dir/index.html.
		const candidates = [file, path.join(file, 'index.html'), `${file}.html`];
		let found = null;
		for (const c of candidates) {
			if (await stat(c).then((s) => s.isFile(), () => false)) {
				found = c;
				break;
			}
		}
		if (found) file = found;
		else {
			const navigation = req.headers['sec-fetch-mode'] === 'navigate' || (!path.extname(pathname) && /text\/html/.test(req.headers.accept ?? ''));
			if (!navigation) return res.writeHead(404, headersFor(pathname)).end('not found');
			file = path.join(DIST, 'index.html');
			pathname = '/index.html';
		}
		try {
			const body = await readFile(file);
			res.writeHead(200, { 'Content-Type': TYPES[path.extname(file)] || 'application/octet-stream', ...headersFor(pathname) });
			res.end(req.method === 'HEAD' ? undefined : body);
		} catch {
			res.writeHead(404, headersFor(pathname)).end('not found');
		}
	});
	return new Promise((resolve) => server.listen(p, () => resolve(server)));
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
	await serve();
	console.log(`http://localhost:${port}`);
}
