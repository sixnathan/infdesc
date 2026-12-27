// Entry point: styles, the header, routing, and Lean's background boot. The level view (and
// CodeMirror, inside it) load on demand, so the first paint needs only this bundle.
import './style.css';
import { h, $, clear, icon } from './dom.js';
import { t } from './i18n.js';
import { applyAppearance, on as onStore } from './store.js';
import { startSync } from './sync.js';
import { startCollecting } from './collect.js';
import { startTelemetry } from './telemetry.js';
import { reloadForNewVersion } from './reload.js';
import { loadGame, game, continueLevel, worldImports } from './game.js';
import { onRoute, href, go } from './router.js';
import { bootLean, onStatus, retryLean } from './lean.js';
import { levelImports } from './leveldoc.js';
import { createMenu } from './menu.js';
import { openSettings, openShortcuts } from './views/settings.js';
import { renderLanding } from './views/landing.js';
import { renderMap } from './views/map.js';
import { renderGym } from './views/gym.js';
import { renderLesson } from './views/lesson.js';
import { renderNotebook } from './views/notebook.js';
import { createScene } from './scene.js';

applyAppearance();

// The pixel landscape behind every page; it holds still under the level page, which covers it.
// The scene is decoration: without it (no WebGL2, a shader the GPU refuses) the pages still work.
let scene;
try {
	scene = createScene();
} catch (e) {
	console.warn('landscape off:', e);
	scene = { canvas: null, setLive() {}, setPlace() {} };
}
if (scene.canvas) document.body.prepend(scene.canvas);

const main = $('#main');
let current = null; // { name, view } of the mounted page
let levelModule = null;
const loadLevelModule = () => (levelModule ??= import('./views/level.js').catch((e) => ((levelModule = null), reloadForNewVersion(e))));

// ---- header -------------------------------------------------------------------------------------
function leanPill() {
	const dot = h('span.dot');
	const text = h('span.pill-text');
	const bar = h('span.pill-bar', h('span'));
	const pill = h('button.pill', { type: 'button', 'aria-live': 'polite', title: '' }, dot, text, bar);
	onStatus((s) => {
		pill.dataset.phase = s.checking && s.phase === 'ready' ? 'checking' : s.phase;
		const pct = s.total ? Math.round((100 * s.got) / s.total) : 0;
		bar.firstChild.style.width = `${pct}%`;
		const mb = (n) => (n / 1e6).toFixed(0);
		let label;
		switch (s.phase) {
			case 'download':
			case 'restarting':
				label = s.total ? `${s.phase === 'restarting' ? t('lean.restarting') : t('lean.downloading', { what: 'Lean' })} ${pct}%` : t('lean.starting');
				pill.title = s.total ? t('lean.progress', { got: mb(s.got), total: mb(s.total) }) : '';
				break;
			case 'starting':
				label = t('lean.starting');
				break;
			case 'ready':
				label = s.checking ? t('lean.checking') : t('lean.ready');
				pill.title = s.version ? `Lean ${s.version}` : '';
				break;
			case 'error':
				label = t('lean.error');
				pill.title = s.error ?? '';
				break;
			case 'unsupported':
				label = t('lean.error');
				pill.title = t('lean.unsupported', { what: s.error });
				break;
			default:
				label = t('lean.idle');
		}
		text.textContent = label;
		pill.disabled = s.phase !== 'error';
	});
	pill.addEventListener('click', () => retryLean());
	return pill;
}

function buildHeader() {
	const tools = $('#tools');
	clear(
		tools,
		h('div.page-tools', { id: 'page-tools' }),
		leanPill(),
		createMenu(() => [
			...pageMenu(),
			[
				{ label: t('nav.home'), href: href.home() },
				{ label: t('nav.map'), href: href.map() },
				{ label: t('nav.gym'), href: href.gym() },
				{ label: t('notes.title'), href: href.notes() }
			],
			[
				{ label: t('nav.shortcuts'), run: openShortcuts },
				{ label: t('nav.settings'), run: openSettings }
			]
		])
	);
}

// Items a page adds in front of the menu: fn() -> [[{ label, href | run }, …], …].
let pageMenu = () => [];
export function setPageMenu(fn) {
	pageMenu = fn ?? (() => []);
}

export function setCrumbs(items) {
	const nav = $('#crumbs');
	clear(
		nav,
		items.map((it, i) => [
			i ? h('span.sep', { 'aria-hidden': 'true' }, '/') : null,
			it.href ? h('a', { href: it.href }, it.label) : h('span', { 'aria-current': 'page' }, it.label)
		])
	);
}

export function setPageTools(...children) {
	clear($('#page-tools'), ...children);
}

// ---- routing --------------------------------------------------------------------------------------
async function show(route) {
	scene.setLive(route.name !== 'level');
	scene.setPlace({ home: 0, map: 1, world: 1, gym: 2, lesson: 3 }[route.name] ?? 0);
	// Set first: a level returns early below, and kept the home page's top bar.
	document.body.dataset.route = route.name; // the home page hides the name in the top bar: its title is the page
	if (route.name === 'level') {
		const mod = await loadLevelModule();
		if (current?.name === 'level') {
			current.view.load(route.id);
			return;
		}
		unmount();
		current = { name: 'level', view: mod.mountLevel(main, route.id, { setCrumbs, setPageTools, setPageMenu }) };
		return;
	}
	unmount();
	setPageTools();
	main.className = `page-${route.name}`;
	if (route.name === 'home') current = { name: 'home', view: renderLanding(main, { setCrumbs }) };
	else if (route.name === 'gym') current = { name: 'gym', view: renderGym(main, route.id, { setCrumbs }) };
	else if (route.name === 'notes') current = { name: 'notes', view: renderNotebook(main, { setCrumbs }) };
	else if (route.name === 'lesson') current = { name: 'lesson', view: renderLesson(main, route.id, { setCrumbs }) };
	else if (route.name === 'map' || route.name === 'world') current = { name: 'map', view: renderMap(main, route.name === 'world' ? route.id : null, { setCrumbs }) };
	else {
		setCrumbs([]);
		clear(main, h('section.notfound', h('h1', t('nf.title')), h('p', t('nf.body')), h('a.btn.primary', { href: href.home() }, t('nav.home'))));
		current = { name: 'notfound' };
	}
	document.title = route.name === 'gym' ? `${t('gym.title')} · ${t('app.title')}` : route.name === 'notes' ? `${t('notes.title')} · ${t('app.title')}` : route.name === 'lesson' ? `${game.worldById.get(route.id)?.title ?? ''} · ${t('app.title')}` : route.name === 'home' ? `${t('app.title')}: ${t('app.subtitle')}` : `${route.name === 'world' ? (game.worldById.get(route.id)?.title ?? t('map.title')) : t('map.title')} · ${t('app.title')}`;
}

function unmount() {
	current?.view?.destroy?.();
	setPageMenu();
	current = null;
}

// ---- global keys ----------------------------------------------------------------------------------
addEventListener('keydown', (e) => {
	const typing = e.target.closest?.('input, textarea, select, [contenteditable=true], .cm-editor');
	if (e.key === '?' && !typing && !e.ctrlKey && !e.metaKey) {
		e.preventDefault();
		openShortcuts();
	}
});

// ---- start ----------------------------------------------------------------------------------------
async function start() {
	buildHeader();
	try {
		await loadGame();
	} catch (e) {
		console.error(e);
		clear(main, h('section.notfound', h('h1', t('app.loadFailed')), h('p', e.message)));
		return;
	}
	// Boot Lean right away with the imports of the level the player will most likely open next.
	const route = location.hash.match(/^#\/level\/(.+)$/);
	const target = (route && game.levels.get(decodeURIComponent(route[1]))) || continueLevel();
	if (target) bootLean(levelImports(target));
	else if (game.worlds[0]) bootLean(worldImports(game.worlds[0]));
	onRoute(show);
	// Progress changes (import/erase) re-render list pages.
	onStore('progress', () => current?.view?.refresh?.());
	onStore('settings', ({ name }) => {
		if (name === 'rules') current?.view?.refresh?.();
	});
	if (!location.hash) history.replaceState(null, '', href.home());
	// Ask the browser to keep this site's storage (proofs) when it is short of space, and start the
	// cloud backup if it is on.
	navigator.storage?.persist?.().catch(() => {});
	startSync();
	sessionStorage.removeItem('infdesc:boot-retry');
	startCollecting();
	startTelemetry();
	// Load the level view in idle time, so the first level opens without a network round trip.
	(globalThis.requestIdleCallback ?? setTimeout)(() => loadLevelModule());
}

start();

// Safari (WebKit) currently crashes on some proofs: an upstream WebAssembly issue.
function safariBanner() {
	const ua = navigator.userAgent;
	if (!/AppleWebKit/.test(ua) || /Chrome|Chromium|Edg\//.test(ua)) return;
	try {
		if (localStorage.getItem('infdesc:safari-dismissed')) return;
	} catch {}
	const bar = h(
		'div.banner.banner-warn',
		{ role: 'status' },
		icon('alert', 18),
		h('span', t('app.safari')),
		h(
			'button.btn.btn-sm',
			{
				type: 'button',
				on: {
					click: () => {
						bar.remove();
						try {
							localStorage.setItem('infdesc:safari-dismissed', '1');
						} catch {}
					}
				}
			},
			t('app.dismiss')
		)
	);
	document.body.insertBefore(bar, main);
}
safariBanner();
