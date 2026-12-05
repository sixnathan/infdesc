// Runtime test page (dist/dev.html): drives LeanServer with a plain textarea. Used by
// tools/browser-test.mjs through window.__lean; not part of the game UI.
import { LeanServer, makeHeader, importsOf } from '../runtime/lean-service.js';

const $ = (id) => document.getElementById(id);
const t0 = performance.now();
const log = (window.__events = []);
const lean = new LeanServer({
	onProgress: (got, total, what) => ($('status').textContent = `${what}: ${(got / 1e6).toFixed(0)} / ${(total / 1e6).toFixed(0)} MB`),
	onReady: (r) => {
		log.push({ type: 'ready', at: performance.now() - t0, ...r });
		$('status').textContent = `Lean ${r.lean} ready (v${r.version})`;
	},
	onRestart: (reason) => log.push({ type: 'restart', at: performance.now() - t0, reason }),
	onProcessed: ({ version, diagnostics }) => {
		$('diags').textContent = `v${version}\n` + diagnostics.map((d) => `${d.range.start.line + 1}:${d.range.start.character} [${d.severity}] ${d.message}`).join('\n');
	},
	onLog: (line) => console.debug('[lean]', line),
	onError: (e) => {
		log.push({ type: 'error', message: e.message });
		$('status').textContent = `error: ${e.message}`;
	}
});
window.__order = [];
lean.addEventListener('diagnostics', (e) => window.__order.push(['diagnostics', e.detail[1]]));
lean.addEventListener('processed', (e) => window.__order.push(['processed', e.detail.version]));
Object.assign(window, { __lean: lean, __t0: t0, LeanServer, makeHeader, importsOf });

const params = new URLSearchParams(location.search);
// ?boot=GameKit,Mathlib.Tactic boots with that header only; ?doc=<text> opens a document.
if (params.has('boot')) lean.boot(params.get('boot').split(',').filter(Boolean));
else if (params.has('doc')) lean.start(params.get('doc'));
$('doc').value = lean.text ?? '';
$('doc').addEventListener('input', () => lean.change($('doc').value));
$('doc').addEventListener('click', async () => {
	const ta = $('doc');
	const { line, character } = lean.positionAt(ta.selectionStart, ta.value);
	const g = await lean.goals(line, character).catch((e) => ({ rendered: e.message }));
	$('goals').textContent = g?.rendered ?? 'no goals';
});
