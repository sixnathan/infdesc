// Page side of the Lean language server: downloads the build, starts `lean --worker` in a web
// worker, and speaks LSP to it through a shared ring buffer. Framework-free; one instance holds
// one Lean process editing one document.
//
//   const lean = new LeanServer({ onDiagnostics, onRestart, ... });  // URLs default to the build's
//   lean.boot(['GameKit']);                    // landing page: start Lean before a level is chosen
//   const v = lean.setDocument(levelText);     // level switch (no restart if imports are the same)
//   const { diagnostics } = await lean.processed(v);
//   lean.change(editedText);                   // typing: held while Lean is still checking
//   const goals = await lean.goals(line, character);
//   lean.prefetch(['Mathlib.Tactic']);         // warm the pack cache for the next world
//
// Events (also delivered to the matching on* callback, see the constructor): progress,
// diagnostics, processing, processed, ready, restart, log, error.
import { RING_DROP_LIBRARY, RING_HEADER, createRing, writeRing } from './ring.js';
import { importsOf, isCore } from './header.js';

export { importsOf };
export const DEFAULT_URI = 'file:///work/Main.lean';
/** @deprecated use DEFAULT_URI or the `uri` option */
export const DOC_URI = DEFAULT_URI;

// Filled in by scripts/build.mjs (esbuild `define`); undefined in an unbundled page.
/* global __LEAN_BASE__, __LEAN_MANIFEST__, __LEAN_WORKER__ */
const BUILD = {
	base: typeof __LEAN_BASE__ !== 'undefined' ? __LEAN_BASE__ : undefined,
	manifest: typeof __LEAN_MANIFEST__ !== 'undefined' ? __LEAN_MANIFEST__ : undefined,
	worker: typeof __LEAN_WORKER__ !== 'undefined' ? __LEAN_WORKER__ : undefined
};

// The header (import lines) a document for `imports` starts with. Documents that begin with the
// same header share one Lean process, so generate every level's text from this.
export function makeHeader(imports) {
	return imports.map((m) => `import ${m}\n`).join('');
}

const importsKey = (text) => importsOf(text).join('\n');

const params = new URLSearchParams(globalThis.location?.search ?? '');
const URL_DEBUG = params.has('debug');
// Threads Lean can run at once. Finished threads are reclaimed on demand (see scripts/build.mjs),
// so this only has to cover Lean's peak concurrency; each one costs ~12 MB. Lean blocks for good
// when the pool runs out, and the server keeps several threads per snapshot: fast edits to a file
// of ~100 declarations exhausted 12.
const POOL_SIZE = (URL_DEBUG && Number(params.get('pool'))) || 24;
// With Mathlib loaded Lean keeps far more threads alive (~107 for exact? on Mathlib.Tactic), and
// each stack comes out of the 4 GB heap the library already mostly fills: a bigger pool, and 1 MB
// thread stacks instead of 8 (Lean reports deep recursion as an error if one runs out).
const LIBRARY_POOL_SIZE = (URL_DEBUG && Number(params.get('pool'))) || 128;
const LIBRARY_ARGS = ['--tstack=1024'];
const THREADS = (URL_DEBUG && Number(params.get('j'))) || 2;
// Proofs are checked in line rather than as separate tasks: on two threads that is 3-9x faster.
const DEFAULT_OPTIONS = ['-DElab.async=false'];
// Extra Lean options for experiments: ?debug&D=Elab.async=true
const URL_OPTIONS = URL_DEBUG ? params.getAll('D').map((d) => `-D${d}`) : [];
// While Lean is still checking one version, newer text waits for it to finish, so cancelled checks
// cannot pile up and use up the thread pool.
// If Lean sends nothing at all for this long while a check is outstanding, start a fresh one.
const STALL_MS = 8000;
// Restarts that follow each other this closely count as a crash loop; after a few, give up.
const CRASH_WINDOW_MS = 15000;
const MAX_CRASHES = 3;

// A download that receives nothing for this long is abandoned and tried again: now and then one of
// the parallel downloads stalls for good without failing.
const STALL_DOWNLOAD_MS = 8000;
const DOWNLOAD_ATTEMPTS = 3;

// Fetches a gzip file and hands its decompressed stream to `consume`, retrying a stalled or failed
// download from the start. `onBytes` sees compressed bytes; a retry takes back what it had counted.
async function withGzip(url, onBytes, consume, get = (u, signal) => fetch(u, { signal })) {
	for (let attempt = 1; ; attempt++) {
		const abort = new AbortController();
		let counted = 0;
		let timer;
		const poke = () => {
			clearTimeout(timer);
			timer = setTimeout(() => abort.abort(new Error(`download stalled: ${url}`)), STALL_DOWNLOAD_MS);
		};
		try {
			poke();
			const res = await get(url, abort.signal);
			if (!res.ok) throw new Error(`${url}: HTTP ${res.status}`);
			const body = res.body.pipeThrough(
				new TransformStream({
					transform(chunk, ctl) {
						poke();
						counted += chunk.byteLength;
						onBytes(chunk.byteLength);
						ctl.enqueue(chunk);
					}
				}),
				{ signal: abort.signal }
			);
			return await consume(body.pipeThrough(new DecompressionStream('gzip')));
		} catch (error) {
			onBytes(-counted);
			if (attempt >= DOWNLOAD_ATTEMPTS) throw abort.signal.aborted ? abort.signal.reason : error;
			console.info(`retrying ${url}:`, abort.signal.aborted ? 'stalled' : error.message);
		} finally {
			clearTimeout(timer);
		}
	}
}

// Library packs are named by their contents and Init lives under a versioned path, so a stored
// copy never goes stale. They are large, and browsers do not reliably keep large files in their
// ordinary HTTP cache, so they go into the Cache API.
const PACK_CACHE = 'lean-library-v1';
const INIT_CACHE = 'lean-init-v1';
const openCache = (name) => globalThis.caches?.open(name).catch(() => null) ?? Promise.resolve(null);
// Cache writes in progress by URL, so a prefetch and a Lean start never download one file twice.
const storing = new Map();
const store = (cache, url, res) => {
	const done = cache.put(url, res).catch(() => {}).finally(() => storing.delete(url));
	storing.set(url, done);
	return done;
};
const cachedFetch = (name) => async (url, signal) => {
	url = String(url);
	await storing.get(url);
	const cache = await openCache(name);
	const hit = await cache?.match(url).catch(() => null);
	if (hit) return hit;
	const res = await fetch(url, { signal });
	if (res.ok && cache) {
		const [mine, stored] = res.body.tee();
		store(cache, url, new Response(stored, { headers: res.headers }));
		return new Response(mine, { status: res.status, headers: res.headers });
	}
	return res;
};

async function streamInto(stream, target, offset, expected) {
	const reader = stream.getReader();
	let at = offset;
	for (;;) {
		const { done, value } = await reader.read();
		if (done) break;
		if (at + value.byteLength > offset + expected) throw new Error('library chunk larger than expected');
		target.set(value, at);
		at += value.byteLength;
	}
	if (at - offset !== expected) throw new Error('library chunk shorter than expected');
}

const idle = (signal) =>
	new Promise((resolve, reject) => {
		if (signal?.aborted) return reject(signal.reason);
		if (globalThis.requestIdleCallback) requestIdleCallback(() => resolve(), { timeout: 3000 });
		else setTimeout(resolve, 50);
	});

const encoder = new TextEncoder();
const CALLBACKS = { progress: 'onProgress', diagnostics: 'onDiagnostics', processing: 'onProcessing', processed: 'onProcessed', ready: 'onReady', restart: 'onRestart', log: 'onLog', error: 'onError' };

export class LeanServer extends EventTarget {
	/**
	 * @param {object} [o]
	 * @param {string} [o.base] URL of the versioned Lean directory (default: set by the build)
	 * @param {string} [o.manifest] manifest URL, relative to base (default: set by the build, else manifest.json)
	 * @param {string} [o.workerUrl] URL of the bundled lean-worker script (default: set by the build)
	 * @param {string} [o.uri] the document's URI (default file:///work/Main.lean)
	 * @param {boolean} [o.persistInit] keep the Init library in the Cache API too (default true)
	 * @param {string[]} [o.leanOptions] extra Lean options, e.g. ['maxHeartbeats=100000']
	 * @param {boolean} [o.debug] verbose logging (default: ?debug in the page URL)
	 * Callbacks (each also dispatched as an event with the same arguments in `detail`):
	 *   onProgress(received, total, label)          downloading
	 *   onDiagnostics(diagnostics, version, elapsedMs)   every publishDiagnostics (full set)
	 *   onProcessing(ranges, version, done, elapsedMs)   $/lean/fileProgress
	 *   onProcessed({ version, diagnostics, elapsed })   a version is fully checked
	 *   onReady({ lean, version, timings })          a Lean process is up and has the document
	 *   onRestart(reason)                            the process is being replaced ('imports' for a
	 *                                                header change, else a crash/stall description)
	 *   onLog(line)  onError(error)                  stderr lines; a start that failed for good
	 */
	constructor(o = {}) {
		super();
		const base = o.base ?? BUILD.base;
		const workerUrl = o.workerUrl ?? BUILD.worker;
		if (!base || !workerUrl) throw new Error('LeanServer needs `base` and `workerUrl` (scripts/build.mjs provides both)');
		this.base = new URL(base, location.href);
		this.manifestUrl = new URL(o.manifest ?? BUILD.manifest ?? 'manifest.json', this.base);
		this.workerUrl = workerUrl;
		this.uri = o.uri ?? DEFAULT_URI;
		this.debug = o.debug ?? URL_DEBUG;
		this.keepLibrary = this.debug && params.has('keeplib');
		this.persistInit = o.persistInit ?? true;
		this.leanOptions = [...(o.leanOptions ?? []).map((d) => `-D${d}`), ...URL_OPTIONS];
		this.callbacks = {};
		for (const [event, name] of Object.entries(CALLBACKS)) if (o[name]) this.callbacks[event] = o[name];
		this.nextId = 1;
		this.pending = new Map();
		// Document versions only ever grow, across restarts too, so a version names one text.
		this.version = 0;
		this.doneVersion = 0;
		this.diags = new Map();
		this.waiters = [];
		this.sentAt = new Map();
		this.timings = {};
		this.crashes = [];
		this.state = 'idle'; // idle | starting | running | stopped
	}

	// Only the current worker is heard: a crash shows up as an exit and as error events, and a
	// replaced worker may still have messages on the way. (Nothing here refers to the downloaded
	// library, so the handlers don't keep it alive.)
	listen(worker) {
		worker.onmessage = ({ data }) => {
			if (worker === this.worker) this.handleWorker(data);
		};
		worker.onerror = (e) => {
			if (worker === this.worker) this.crashed(e.message || 'Lean worker crashed');
		};
	}

	emit(event, ...args) {
		this.callbacks[event]?.(...args);
		this.dispatchEvent(new CustomEvent(event, { detail: args.length > 1 ? args : args[0] }));
	}

	// ---- public API -------------------------------------------------------------------------

	/** The current document text (what Lean has or will get next). */
	get text() {
		return this._text;
	}

	/** True while a Lean process is up and has the document. */
	get running() {
		return this.state === 'running';
	}

	/** The version the latest text has, or will get once it is sent. */
	get pendingVersion() {
		return this.held || this.openPending ? this.version + 1 : this.version;
	}

	/**
	 * Starts Lean with `text` as the document. Resolves once the process is up and the document is
	 * open (not checked: await processed() for that). Calling it again while starting or running
	 * acts like setDocument.
	 */
	start(text) {
		if (text !== undefined && this.state === 'running') {
			this.setDocument(text);
			return Promise.resolve();
		}
		if (text !== undefined) this._text = text;
		this._text ??= '';
		this.openPending = true;
		this.state = 'starting';
		this.starting ??= this.launchLoop().finally(() => (this.starting = null));
		return this.starting;
	}

	/**
	 * Starts Lean in the background with only a header for `imports`, before any level is open.
	 * Opening a document with the same imports afterwards needs no restart, so this costs nothing
	 * extra: the imports are loaded once.
	 */
	boot(imports = []) {
		if (this.state !== 'idle' && this.state !== 'stopped') return this.starting ?? Promise.resolve();
		return this.start(makeHeader(imports));
	}

	/**
	 * Replaces the whole document (a level switch) and returns the version it gets. With the same
	 * imports this is one didChange sent at once; with different imports Lean is restarted with the
	 * new text (the packs it needs are downloaded or read from the cache first).
	 */
	setDocument(text) {
		if (this.state !== 'running') {
			this.start(text);
			return this.pendingVersion;
		}
		if (importsKey(text) !== this.openedImports) {
			this._text = text;
			this.restart('imports');
			return this.pendingVersion;
		}
		if (text === this._text && !this.held) return this.version;
		this._text = text;
		this.clearHold();
		this.sendChange();
		return this.version;
	}

	/**
	 * An edit (typing). Sent at once if Lean is idle; otherwise held until the current check ends,
	 * newer edits replacing held ones. Returns the version the text will get.
	 * A changed header makes Lean restart by itself (see crashed()).
	 */
	change(text) {
		if (this.state !== 'running') {
			if (text !== this._text) this.start(text);
			return this.pendingVersion;
		}
		if (text === this._text) return this.pendingVersion;
		this._text = text;
		if (this.inFlight !== undefined) {
			this.held = true;
			return this.pendingVersion;
		}
		this.sendChange();
		return this.version;
	}

	/**
	 * Resolves once Lean has finished checking `version` (default: the latest text), or a newer
	 * version that superseded it, with { version, diagnostics, elapsed } of the version that
	 * finished. Survives restarts; rejects only when the server is stopped.
	 */
	processed(version = this.pendingVersion) {
		if (this.doneVersion >= version && this.diags.has(this.doneVersion)) return Promise.resolve(this.result(this.doneVersion));
		return new Promise((resolve, reject) => this.waiters.push({ version, resolve, reject }));
	}

	/** All diagnostics Lean last published for `version` (default: the latest finished one). */
	diagnostics(version = this.doneVersion) {
		return this.diags.get(version)?.diagnostics;
	}

	/** `$/lean/plainGoal` at an LSP position (0-based line, UTF-16 character): { goals: string[], rendered } or null. */
	goals(line, character) {
		return this.request('$/lean/plainGoal', this.position(line, character));
	}

	/** `$/lean/plainTermGoal` at a position: { goal, range } or null. */
	termGoal(line, character) {
		return this.request('$/lean/plainTermGoal', this.position(line, character));
	}

	hover(line, character) {
		return this.request('textDocument/hover', this.position(line, character));
	}

	/** The LSP position of a string offset in the current text. */
	positionAt(offset, text = this._text ?? '') {
		let line = 0;
		let start = 0;
		for (let i = text.indexOf('\n'); i !== -1 && i < offset; i = text.indexOf('\n', i + 1)) {
			line++;
			start = i + 1;
		}
		return { line, character: offset - start };
	}

	/**
	 * Downloads the packs `modules` need into the Cache API, one at a time in idle time, without
	 * touching the running Lean. Resolves to { packs, cached, fetched, bytes } (bytes fetched now).
	 */
	async prefetch(modules, { signal } = {}) {
		const status = await this.packStatus(modules);
		const cache = await openCache(PACK_CACHE);
		let fetched = 0;
		let bytes = 0;
		if (cache) {
			for (const p of status.missing) {
				await idle(signal);
				await storing.get(p.url.href);
				if (await cache.match(p.url.href)) continue;
				const res = await fetch(p.url, { signal, priority: 'low' });
				if (!res.ok) throw new Error(`${p.url}: HTTP ${res.status}`);
				await store(cache, p.url.href, res);
				fetched++;
				bytes += p.bytes;
			}
		}
		return { packs: status.packs, cached: status.packs - status.missing.length, fetched, bytes };
	}

	/** Which of the packs `modules` need are already cached: { packs, bytes, missing: [{url, bytes}], missingBytes }. */
	async packStatus(modules) {
		const extra = await this.extraLibrary(await this.loadManifest(), modules);
		if (!extra) return { packs: 0, bytes: 0, missing: [], missingBytes: 0 };
		const cache = await openCache(PACK_CACHE);
		const missing = [];
		for (const p of extra.packs) if (!(await cache?.match(p.url.href).catch(() => null))) missing.push({ url: p.url, bytes: p.bytes });
		return {
			packs: extra.packs.length,
			bytes: extra.packs.reduce((n, p) => n + p.bytes, 0),
			missing,
			missingBytes: missing.reduce((n, p) => n + p.bytes, 0)
		};
	}

	/** Replaces the Lean process (keeps the document and its version history). */
	restart(reason = 'restart') {
		this.teardown(reason);
		this.emit('restart', reason);
		return this.start();
	}

	/** Stops Lean for good (until start() is called again). */
	stop() {
		this.teardown('stopped');
		this.state = 'stopped';
		for (const w of this.waiters) w.reject(new Error('Lean stopped'));
		this.waiters = [];
	}

	request(method, params) {
		if (this.state !== 'running') return Promise.reject(new Error('Lean is not running'));
		const id = this.nextId++;
		return new Promise((resolve, reject) => {
			this.pending.set(id, { resolve, reject });
			this.send({ id, method, params });
		});
	}

	notify(method, params) {
		this.send({ method, params });
	}

	// ---- starting ---------------------------------------------------------------------------

	async launchLoop() {
		try {
			for (;;) {
				const key = importsKey(this._text);
				const t0 = performance.now();
				const bundle = await this.download(key);
				if (this.state === 'stopped') return;
				if (importsKey(this._text) !== key) continue; // imports changed while downloading
				this.ring = createRing();
				this.libraryDropped = false;
				const worker = await this.launch(bundle);
				if (this.state === 'stopped') return void worker.terminate();
				if (importsKey(this._text) !== key) {
					worker.terminate();
					continue;
				}
				this.listen(worker);
				this.worker = worker;
				this.timings.workerReady = performance.now() - t0;
				this.state = 'running';
				// `lean --worker` reads this but never answers it: not a pending request, or the watchdog
				// would take Lean's silence once it is idle for a hang.
				this.send({ id: this.nextId++, method: 'initialize', params: { processId: null, rootUri: null, capabilities: {} } });
				this.openedImports = key;
				this.clearHold();
				this.openPending = false;
				const version = ++this.version;
				this.inFlight = version;
				this.sentAt.set(version, performance.now());
				this.lastHeard = performance.now();
				clearInterval(this.watchdog);
				this.watchdog = setInterval(() => this.checkStall(), 1000);
				this.notify('textDocument/didOpen', { textDocument: { uri: this.uri, languageId: 'lean4', version, text: this._text } });
				this.emit('ready', { lean: this.lean, version, timings: { ...this.timings } });
				if (!this.pruned) {
					this.pruned = true;
					idle().then(() => this.pruneCaches()).catch(() => {});
				}
				return;
			}
		} catch (error) {
			if (this.state === 'starting') this.state = 'idle';
			this.emit('error', error);
			throw error;
		}
	}

	loadManifest() {
		this.manifest ??= fetch(this.manifestUrl).then((r) => {
			if (!r.ok) throw new Error(`${this.manifestUrl}: HTTP ${r.status}`);
			return r.json();
		});
		return this.manifest.catch((e) => {
			this.manifest = undefined;
			throw e;
		});
	}

	libraryUrl(manifest) {
		const lib = manifest.packs ?? manifest.mathlib;
		return lib && new URL(lib, this.manifestUrl);
	}

	// The library packs (beyond Init) and files the modules need, or null for Init alone.
	async extraLibrary(manifest, modules) {
		const wanted = modules.filter((m) => !isCore(m));
		const url = this.libraryUrl(manifest);
		if (!wanted.length || !url) return null;
		this.libraryIndex ??= fetch(url).then((r) => {
			if (!r.ok) throw new Error(`${url}: HTTP ${r.status}`);
			return r.json();
		});
		const index = await this.libraryIndex.catch((e) => {
			this.libraryIndex = undefined;
			throw e;
		});
		const seen = new Set();
		const stack = [...wanted];
		const packs = new Set();
		const files = [];
		while (stack.length) {
			const m = stack.pop();
			const entry = index.modules[m];
			// Unknown modules are left for Lean to report.
			if (seen.has(m) || !entry) continue;
			seen.add(m);
			stack.push(...entry.i);
			for (const f of entry.f) {
				packs.add(f[1]);
				files.push(f);
			}
		}
		if (!files.length) return null;
		return { packs: [...packs].sort((a, b) => a - b).map((i) => ({ ...index.packs[i], index: i, url: new URL(index.packs[i].path, url) })), files, modules: seen.size };
	}

	async download(key) {
		const t0 = performance.now();
		const manifest = await this.loadManifest();
		const lib = manifest.library;
		const extra = await this.extraLibrary(manifest, key ? key.split('\n') : []);
		const extraBytes = extra ? extra.packs.reduce((n, p) => n + p.bytes, 0) : 0;
		const total = manifest.wasm.bytes + lib.chunks.reduce((n, c) => n + c.bytes, 0) + extraBytes;
		let received = 0;
		const label = extra ? `Lean + ${extra.modules} modules` : 'Lean';
		const tick = (n) => {
			received += n;
			this.emit('progress', received, total, label);
		};
		const wasmPromise = this.wasmModule
			? Promise.resolve(this.wasmModule)
			: withGzip(new URL(manifest.wasm.path, this.base), tick, (s) =>
					WebAssembly.compileStreaming(new Response(s, { headers: { 'Content-Type': 'application/wasm' } }))
				);
		if (this.wasmModule) tick(manifest.wasm.bytes);
		// One ordinary buffer per chunk, transferred (not shared) to the worker, which frees them
		// outright once Lean has read the library.
		const fetchChunk = async (path, offset, size, get) => {
			const buffer = new ArrayBuffer(size);
			await withGzip(path, tick, (s) => streamInto(s, new Uint8Array(buffer), 0, size), get);
			return { offset, buffer };
		};
		const initGet = this.persistInit ? cachedFetch(INIT_CACHE) : undefined;
		const initChunks = lib.chunks.map((c) => fetchChunk(new URL(c.path, this.base), c.offset, c.uncompressedBytes, initGet));
		// Extra packs sit after Init in one address space, so the worker treats them all alike.
		let files = lib.files;
		const extraChunks = [];
		if (extra) {
			const base = new Map();
			let at = lib.totalBytes;
			const packGet = cachedFetch(PACK_CACHE);
			for (const p of extra.packs) {
				base.set(p.index, at);
				extraChunks.push(fetchChunk(p.url, at, p.uncompressedBytes, packGet));
				at += p.uncompressedBytes;
			}
			files = files.concat(extra.files.map(([path, pack, offset, bytes]) => [path, base.get(pack) + offset, bytes]));
		}
		const chunks = await Promise.all([...initChunks, ...extraChunks]);
		this.wasmModule = await wasmPromise;
		this.timings.download = performance.now() - t0;
		return { chunks, files, moduleUrl: new URL(manifest.module, this.base).href, lean: manifest.lean, library: !!extra };
	}

	launch(bundle) {
		const worker = new Worker(this.workerUrl, { type: 'module', name: 'lean-server' });
		const init = { type: 'init', ...bundle, wasmModule: this.wasmModule, ring: this.ring, args: [...(bundle.library ? LIBRARY_ARGS : []), '-j' + THREADS, '-Dserver.reportDelayMs=0', ...DEFAULT_OPTIONS, ...this.leanOptions, '--worker'], poolSize: bundle.library ? LIBRARY_POOL_SIZE : POOL_SIZE, debug: this.debug };
		this.lean = bundle.lean;
		const transfer = bundle.chunks.map((c) => c.buffer);
		return new Promise((resolve, reject) => {
			worker.onmessage = ({ data }) => {
				if (data.type === 'ready') resolve(worker);
				else this.handleWorker(data, reject);
			};
			worker.onerror = (e) => reject(new Error(e.message || 'Lean worker failed to start'));
			worker.postMessage(init, transfer);
		});
	}

	// Drops cached Init copies of other Lean builds and packs the current library no longer uses.
	async pruneCaches() {
		const init = await openCache(INIT_CACHE);
		for (const req of (await init?.keys()) ?? []) if (!req.url.startsWith(this.base.href)) await init.delete(req);
		const index = await this.libraryIndex?.catch(() => null);
		const url = this.libraryUrl(await this.loadManifest());
		if (!index || !url) return;
		const keep = new Set(index.packs.map((p) => new URL(p.path, url).href));
		const packs = await openCache(PACK_CACHE);
		for (const req of (await packs?.keys()) ?? []) if (!keep.has(req.url)) await packs.delete(req);
	}

	// ---- running ----------------------------------------------------------------------------

	handleWorker(data, reject) {
		if (data.type === 'lsp') {
			if (this.debug) console.debug('lean →', data.text.slice(0, 300));
			this.receive(JSON.parse(data.text));
		} else if (data.type === 'log') this.emit('log', data.text);
		else if (data.type === 'library-dropped') this.libraryDropped = true;
		else if (data.type === 'exit') {
			if (reject) reject(new Error(`Lean exited: ${data.code}`));
			else this.crashed(`Lean exited (${data.code})`);
		}
	}

	teardown(reason) {
		clearInterval(this.watchdog);
		this.clearHold();
		this.worker?.terminate();
		this.worker = null;
		this.inFlight = undefined;
		for (const { reject } of this.pending.values()) reject(new Error(reason));
		this.pending.clear();
		if (this.state === 'running') this.state = 'idle';
	}

	crashed(reason) {
		if (this.state !== 'running') return;
		// Lean's worker exits on purpose when the file header changes; start a fresh one.
		const now = performance.now();
		this.crashes = this.crashes.filter((t) => now - t < CRASH_WINDOW_MS).concat(now);
		if (this.crashes.length > MAX_CRASHES && importsKey(this._text) === this.openedImports) {
			this.stop();
			this.emit('error', new Error(`Lean keeps stopping: ${reason}`));
			return;
		}
		this.restart(reason).catch((e) => this.emit('log', `restart failed: ${e.message}`));
	}

	send(msg) {
		if (this.debug) console.debug('→ lean', JSON.stringify(msg).slice(0, 200));
		const body = encoder.encode(JSON.stringify({ jsonrpc: '2.0', ...msg }));
		const head = encoder.encode(`Content-Length: ${body.length}\r\n\r\n`);
		const all = new Uint8Array(head.length + body.length);
		all.set(head);
		all.set(body, head.length);
		writeRing(this.ring, all);
	}

	receive(msg) {
		this.lastHeard = performance.now();
		if (msg.id !== undefined && msg.method === undefined) {
			const p = this.pending.get(msg.id);
			if (!p) return;
			this.pending.delete(msg.id);
			if (msg.error) p.reject(Object.assign(new Error(msg.error.message), { code: msg.error.code }));
			else p.resolve(msg.result);
			return;
		}
		if (msg.id !== undefined) {
			// Server-to-client requests (refresh hints and the like): acknowledge them.
			this.send({ id: msg.id, result: null });
			return;
		}
		const p = msg.params;
		if (msg.method === 'textDocument/publishDiagnostics') {
			const v = p.version;
			this.diags.set(v, { diagnostics: p.diagnostics });
			this.diags.delete(v - 50);
			this.emit('diagnostics', p.diagnostics, v, this.elapsed(v));
		} else if (msg.method === '$/lean/fileProgress') {
			const done = p.processing.length === 0;
			const v = p.textDocument.version;
			if (done && v >= (this.inFlight ?? Infinity)) {
				this.inFlight = undefined;
				if (this.held) this.flushHeld();
			}
			this.emit('processing', p.processing, v, done, this.elapsed(v));
			if (done) this.finished(v);
			if (done && !this.libraryDropped && !this.keepLibrary) this.dropLibrary();
		}
	}

	finished(v) {
		if (v < this.doneVersion) return;
		this.doneVersion = v;
		// A file without messages may never get a publishDiagnostics for its version.
		if (!this.diags.has(v)) this.diags.set(v, { diagnostics: [] });
		const result = this.result(v);
		this.emit('processed', result);
		const ready = this.waiters.filter((w) => w.version <= v);
		this.waiters = this.waiters.filter((w) => w.version > v);
		for (const w of ready) w.resolve(result);
	}

	result(v) {
		return { version: v, diagnostics: this.diags.get(v)?.diagnostics ?? [], elapsed: this.elapsed(v) };
	}

	checkStall() {
		const waiting = this.inFlight !== undefined || this.pending.size > 0;
		if (waiting && this.worker && performance.now() - this.lastHeard > STALL_MS) {
			clearInterval(this.watchdog);
			this.crashed('Lean stopped responding');
		}
	}

	dropLibrary() {
		Atomics.store(new Int32Array(this.ring, 0, RING_HEADER / 4), RING_DROP_LIBRARY, 1);
		// The worker only looks at the flag when it next waits for input: nudge it.
		this.notify('$/cancelRequest', { id: -1 });
	}

	elapsed(version) {
		const t = this.sentAt.get(version);
		return t === undefined ? null : performance.now() - t;
	}

	clearHold() {
		this.held = false;
	}

	flushHeld() {
		const held = this.held;
		this.clearHold();
		if (held && this.state === 'running') this.sendChange();
	}

	sendChange() {
		const version = ++this.version;
		this.inFlight = version;
		this.sentAt.set(version, performance.now());
		this.sentAt.delete(version - 50);
		this.notify('textDocument/didChange', {
			textDocument: { uri: this.uri, version },
			contentChanges: [{ text: this._text }]
		});
	}

	position(line, character) {
		return { textDocument: { uri: this.uri }, position: { line, character } };
	}
}
