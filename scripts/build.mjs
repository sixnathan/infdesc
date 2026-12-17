// Builds the site into dist/:
//   - the Lean build (vendor/lean, see scripts/fetch-lean.mjs) under a versioned, immutable path
//     /lean/<version>-<source>-<patches>/, with the lean.mjs glue patched (see PATCHES);
//   - library packs beyond Init (Mathlib, GameKit) from the packs directory, if present:
//     --packs=DIR or INFDESC_PACKS=DIR, default build/packs (library.json + lib-*.pack.gz, as
//     written by leaninbrowser's scripts/mathlib/pack.mjs);
//   - a content-addressed manifest-<hash>.json describing all of it;
//   - the game data build/game/game.json (tools/extract.mjs), if present, as /game-<hash>.json
//     (immutable) and /game.json;
//   - the frontend: web/main.js + web/index.html, and the runtime test page web/dev.js +
//     web/dev.html when present. HTML placeholders: %APP% (script URL), %CSS% (stylesheet <link>
//     or nothing), %WORKER%, %LEAN% (base URL), %MANIFEST%, %GAME% (game data URL). Scripts get
//     __LEAN_BASE__, __LEAN_MANIFEST__, __LEAN_WORKER__ (LeanServer's defaults) and __GAME_URL__
//     as compile-time constants;
//   - web/public/* copied as is; _headers with cross-origin isolation and immutable caching.
import { build } from 'esbuild';
import { copyFile, cp, link, mkdir, readFile, readdir, rm, writeFile } from 'node:fs/promises';
import { existsSync } from 'node:fs';
import { createHash } from 'node:crypto';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = path.dirname(path.dirname(fileURLToPath(import.meta.url)));
const DIST = path.join(ROOT, 'dist');
const WEB = path.join(ROOT, 'web');
const flag = (name) => process.argv.find((a) => a.startsWith(`--${name}=`))?.split('=').slice(1).join('=');
const PACKS = path.resolve(ROOT, flag('packs') ?? process.env.INFDESC_PACKS ?? 'build/packs');
const GAME_JSON = path.resolve(ROOT, flag('game') ?? process.env.INFDESC_GAME ?? 'build/game/game.json');
const hash = (data, n = 16) => createHash('sha256').update(data).digest('hex').slice(0, n);

// Patches to the Emscripten glue so Lean's language server can run on a thread that never
// returns to its event loop (ours blocks inside Lean's main for the page's whole life):
//  - a configurable pre-created thread pool: threads created later only start once the creating
//    thread returns to its event loop;
//  - finished threads report back through a shared queue the worker polls, instead of a
//    postMessage that would never be delivered, so their workers go back to the pool.
const PATCHES = [
	// Before growing the pool (a new nested Worker cannot start while Lean holds this thread),
	// hand back threads that have already finished, waiting briefly for one if needed.
	[
		'getNewWorker(){if(PThread.unusedWorkers.length==0){',
		'getNewWorker(){if(PThread.unusedWorkers.length==0&&Module["reclaimWorkers"])Module["reclaimWorkers"]();if(PThread.unusedWorkers.length==0){'
	],
	['var pthreadPoolSize=4;', 'var pthreadPoolSize=Module["pthreadPoolSize"]||4;'],
	['worker.postMessage({cmd:1,handlers,wasmMemory,wasmModule})', 'worker.postMessage({cmd:1,handlers,wasmMemory,wasmModule,cleanupQueue:Module["cleanupQueue"]})'],
	['if(cmd==1){let messageQueue=[];', 'if(cmd==1){globalThis.__cleanupQueue=msgData.cleanupQueue;let messageQueue=[];'],
	[
		'var cleanupThread=pthread_ptr=>{var worker=PThread.pthreads[pthread_ptr];PThread.returnWorkerToPool(worker)};',
		'var cleanupThread=pthread_ptr=>{var worker=PThread.pthreads[pthread_ptr];if(worker)PThread.returnWorkerToPool(worker)};Module["cleanupThread"]=cleanupThread;Module["getPThread"]=()=>PThread;'
	],
	[
		'function __emscripten_thread_cleanup(thread){thread>>>=0;if(!ENVIRONMENT_IS_PTHREAD)cleanupThread(thread);else postMessage({cmd:6,thread})}',
		'function __emscripten_thread_cleanup(thread){thread>>>=0;if(!ENVIRONMENT_IS_PTHREAD)cleanupThread(thread);else if(globalThis.__cleanupQueue){var q=new Int32Array(globalThis.__cleanupQueue);var i=Atomics.add(q,0,1);Atomics.store(q,1+i%(q.length-1),thread)}else postMessage({cmd:6,thread})}'
	]
];

const lock = JSON.parse(await readFile(path.join(ROOT, 'lean.lock.json'), 'utf8'));
const vendor = path.join(ROOT, 'vendor', 'lean');
for (const name of Object.keys(lock.files)) {
	if (!existsSync(path.join(vendor, name))) throw new Error(`vendor/lean/${name} missing: run node scripts/fetch-lean.mjs`);
}
// Everything under this path is immutable: it changes name when the Lean build or the patches do.
const leanDir = `lean/${lock.lean}-${lock.source.match(/[0-9a-f]{40}/)[0].slice(0, 8)}-${hash(JSON.stringify(PATCHES), 6)}`;
const LEAN_OUT = path.join(DIST, leanDir);

await rm(DIST, { recursive: true, force: true });
await mkdir(LEAN_OUT, { recursive: true });

// Hard links where possible: the files are large and never modified in place.
const place = (from, to) => link(from, to).catch(() => copyFile(from, to));

for (const name of Object.keys(lock.files)) {
	if (name === 'lean.mjs') continue;
	await place(path.join(vendor, name), path.join(LEAN_OUT, name));
}
let glue = await readFile(path.join(vendor, 'lean.mjs'), 'utf8');
for (const [from, to] of PATCHES) {
	if (glue.split(from).length !== 2) throw new Error(`lean.mjs patch did not apply: ${from.slice(0, 60)}`);
	glue = glue.replace(from, to);
}
await writeFile(path.join(LEAN_OUT, 'lean.mjs'), glue);

// Library packs beyond Init, fetched only by documents whose imports need them.
let packs;
let packModules = 0;
if (existsSync(path.join(PACKS, 'library.json'))) {
	const library = await readFile(path.join(PACKS, 'library.json'));
	const index = JSON.parse(library);
	await mkdir(path.join(LEAN_OUT, 'packs'));
	for (const p of index.packs) {
		const from = path.join(PACKS, p.path);
		if (!existsSync(from)) throw new Error(`${PACKS}: library.json lists missing pack ${p.path}`);
		await place(from, path.join(LEAN_OUT, 'packs', p.path));
	}
	packs = `packs/library-${hash(library)}.json`;
	await writeFile(path.join(LEAN_OUT, packs), library);
	packModules = Object.keys(index.modules).length;
}

const initIndex = JSON.parse(await readFile(path.join(vendor, 'lean-init.index.json'), 'utf8'));
const manifest = JSON.stringify({
	lean: lock.lean,
	module: 'lean.mjs',
	wasm: { path: 'lean.wasm.gz', bytes: lock.files['lean.wasm.gz'].bytes },
	library: {
		totalBytes: initIndex.totalBytes,
		chunks: initIndex.chunks.map(({ path, offset, bytes, uncompressedBytes }) => ({ path, offset, bytes, uncompressedBytes })),
		files: initIndex.files.map(({ path, offset, bytes }) => [path, offset, bytes])
	},
	packs
});
const manifestName = `manifest-${hash(manifest)}.json`;
await writeFile(path.join(LEAN_OUT, manifestName), manifest);

let gameUrl = null;
if (existsSync(GAME_JSON)) {
	const game = packGame(JSON.parse(await readFile(GAME_JSON, 'utf8')));
	gameUrl = `/game-${hash(game)}.json`;
	await writeFile(path.join(DIST, gameUrl), game);
	await writeFile(path.join(DIST, 'game.json'), game);
}

const common = {
	loader: { '.woff2': 'file', '.woff': 'file', '.ttf': 'file', '.png': 'file', '.svg': 'file', '.webp': 'file' },
	assetNames: 'assets/[name]-[hash]',
	publicPath: '/',
	outdir: DIST,
	bundle: true,
	format: 'esm',
	minify: true,
	sourcemap: !!process.env.SOURCEMAPS, // not shipped: SOURCEMAPS=1 for a debugging build
	target: ['chrome120', 'firefox120', 'safari17'],
	entryNames: '[name]-[hash]',
	metafile: true,
	absWorkingDir: ROOT,
	logLevel: 'warning'
};
const outputsOf = (result) => Object.keys(result.metafile.outputs).map((p) => path.basename(p));

// The worker first: the page bundles need its hashed name.
const workerBuild = await build({ ...common, entryPoints: { 'lean-worker': 'runtime/lean-worker.js' } });
const worker = outputsOf(workerBuild).find((p) => /^lean-worker-.*\.js$/.test(p));

const constants = {
	LEAN: `/${leanDir}/`,
	MANIFEST: `/${leanDir}/${manifestName}`,
	WORKER: `/${worker}`,
	GAME: gameUrl ?? '/game.json'
};
const pages = [
	{ name: 'app', js: 'main.js', html: 'index.html' },
	{ name: 'dev', js: 'dev.js', html: 'dev.html' }
].filter((p) => existsSync(path.join(WEB, p.js)));
if (!pages.length) throw new Error('nothing to build: web/main.js (or web/dev.js) is missing');

const pageBuild = await build({
	...common,
	entryPoints: Object.fromEntries(pages.map((p) => [p.name, `web/${p.js}`])),
	splitting: true,
	chunkNames: 'chunks/[name]-[hash]',
	define: {
		__LEAN_BASE__: JSON.stringify(constants.LEAN),
		__LEAN_MANIFEST__: JSON.stringify(constants.MANIFEST),
		__LEAN_WORKER__: JSON.stringify(constants.WORKER),
		__GAME_URL__: JSON.stringify(constants.GAME)
	}
});
const built = {};
for (const [out, meta] of Object.entries(pageBuild.metafile.outputs)) {
	if (!meta.entryPoint) continue;
	const page = pages.find((p) => meta.entryPoint === `web/${p.js}`);
	if (!page) continue; // chunks loaded by dynamic import()
	built[page.name] = { js: path.basename(out), css: meta.cssBundle && path.basename(meta.cssBundle) };
}
for (const p of pages) {
	const src = path.join(WEB, p.html);
	const { js, css } = built[p.name];
	let html = existsSync(src)
		? await readFile(src, 'utf8')
		: '<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n%CSS%\n</head>\n<body>\n<script type="module" src="%APP%"></script>\n</body>\n</html>\n';
	html = html
		.replaceAll('%APP%', `/${js}`)
		.replaceAll('%CSS%', css ? `<link rel="stylesheet" href="/${css}">` : '')
		.replaceAll('%WORKER%', constants.WORKER)
		.replaceAll('%LEAN%', constants.LEAN)
		.replaceAll('%MANIFEST%', constants.MANIFEST)
		.replaceAll('%GAME%', constants.GAME);
	await writeFile(path.join(DIST, p.html), html);
}

if (existsSync(path.join(WEB, 'public'))) await cp(path.join(WEB, 'public'), DIST, { recursive: true });
if (!existsSync(path.join(DIST, 'lean-logo.svg'))) await copyFile(path.join(ROOT, 'runtime', 'lean-logo.svg'), path.join(DIST, 'lean-logo.svg'));

const immutable = ['/lean/*', '/assets/*', '/chunks/*', '/app-*', '/dev-*', '/lean-worker-*', '/game-*'];
await writeFile(
	path.join(DIST, '_headers'),
	`/*
  Cross-Origin-Opener-Policy: same-origin
  Cross-Origin-Embedder-Policy: require-corp
  Cross-Origin-Resource-Policy: same-origin
  X-Content-Type-Options: nosniff
  Referrer-Policy: strict-origin-when-cross-origin
${immutable.map((p) => `\n${p}\n  Cache-Control: public, max-age=31536000, immutable\n`).join('')}`
);

const size = async (dir) => {
	let n = 0;
	for (const e of await readdir(dir, { withFileTypes: true, recursive: true })) if (e.isFile()) n++;
	return n;
};
console.log('built', { pages: built, worker, leanDir, manifest: manifestName, packs: packs ? `${packModules} modules` : null, game: gameUrl, files: await size(DIST) });

// The per-level name lists (inventory states, locked theorems, allowed tactics, ...) repeat the same
// few hundred names on every level: ship each name once, in `names`, and the lists as indexes into
// it (web/game.js unpacks them). Cuts game.json to about a third, which the page parses at start.
function packGame(game) {
	const names = [];
	const index = new Map();
	const id = (s) => {
		if (!index.has(s)) index.set(s, names.push(s) - 1);
		return index.get(s);
	};
	const pack = (a) => (Array.isArray(a) && a.every((x) => typeof x === 'string') ? a.map(id) : a);
	const packAll = (o) => o && typeof o === 'object' && !Array.isArray(o) && Object.fromEntries(Object.entries(o).map(([k, v]) => [k, Array.isArray(v) ? pack(v) : packAll(v) || v]));
	for (const l of Array.isArray(game.levels) ? game.levels : Object.values(game.levels ?? {})) {
		for (const f of ['locked_theorems', 'allowed_tactics', 'provided_before']) if (l[f]) l[f] = pack(l[f]);
		for (const f of ['inventory', 'uses']) if (l[f]) l[f] = packAll(l[f]);
	}
	game.names = names;
	return JSON.stringify(game);
}
