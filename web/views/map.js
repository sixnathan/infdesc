// World map: the worlds as an SVG DAG (layered layout from layout.js), each a pixel signboard
// with its levels as pips below, progress colours, pan / zoom, keyboard navigation, and a side panel with the
// selected world's introduction and level list.
import { h, s, icon, clear } from '../dom.js';
import { t } from '../i18n.js';
import { game, worldStats, worldState, levelState, skippedAhead, missingPrereqs, edgesInto, nextUnsolved, isSolved, worldImports } from '../game.js';
import { layout } from '../layout.js';
import { href, go } from '../router.js';
import { renderMarkdown, inline } from '../markdown.js';
import { PIXEL_ICONS } from '../pixel-icons.js';
import { WORLD_ICONS } from '../world-icons.js';
import { worldBanner } from '../banner.js';
import { prefetch } from '../lean.js';
import { shownTitle, worldTopics, practise } from '../gym.js';

// A world: a square sign (in art pixels of 3 units) with its number, and to its right a plank with
// its name and a pip for each level. Compact, so that the whole tree fits on one screen.
const PX = 3;
const HALF = 7 * PX; // half the sign
const PIP = 5; // pip size; pips are PIP + 2 apart
const TOP = HALF + 5; // from the centre: room above and below the sign
const BOTTOM = HALF + 5;
const SPACING = { tb: { rank: 74, pos: 255 }, lr: { rank: 300, pos: 66 } };

export function renderMap(main, selectedId, { setCrumbs }) {
	const selected = selectedId ? game.worldById.get(selectedId) : null;
	setCrumbs(selected ? [{ label: t('map.title'), href: href.map() }, { label: selected.title }] : [{ label: t('map.title') }]);

	const svg = s('svg.map-svg', { role: 'group', 'aria-label': t('map.title') });
	const viewport = s('g.viewport');
	svg.append(viewport);
	const tip = h('div.map-tip', { role: 'tooltip', hidden: true });
	const canvas = h('div.map-canvas', svg, tip, controls());
	const panel = h('aside.world-panel', { 'aria-live': 'polite' });
	const root = h('div.map-page', canvas, panel);
	// A pinch anywhere on the map page zooms the map, never the whole page (which crops the top bar
	// and the panel). Chrome reports a pinch as wheel + ctrlKey; Safari as gesture events.
	root.addEventListener('wheel', (e) => e.ctrlKey && e.preventDefault(), { passive: false });
	for (const type of ['gesturestart', 'gesturechange']) root.addEventListener(type, (e) => e.preventDefault());
	clear(main, root);

	let orient = null;
	let geom = null; // { nodes: Map id -> {x, y}, bbox }
	const view = { x: 0, y: 0, k: 1 };
	const apply = () => viewport.setAttribute('transform', `translate(${view.x} ${view.y}) scale(${view.k})`);

	function draw() {
		const rect = canvas.getBoundingClientRect();
		orient = pickOrient(rect);
		const sp = SPACING[orient];
		const { ids, tree, extra } = skillTree();
		const L = layout(ids, tree.map((e) => ({ from: e.from, to: e.to, kind: e.kind, edge: e })));
		const at = (p) => (orient === 'tb' ? { x: p.pos * sp.pos, y: p.rank * sp.rank } : { x: p.rank * sp.rank, y: p.pos * sp.pos });
		const nodes = new Map([...L.nodes].map(([id, p]) => [id, at(p)]));
		geom = { nodes };
		const edgeLayer = s('g.edges');
		const nodeLayer = s('g.nodes');
		// The tree's lines; then the other links, drawn straight from world to world, shown only
		// while one of their worlds is hovered or selected.
		for (const e of L.edges) edgeLayer.append(edgeEl(e.edge, e.points.map(at)));
		for (const e of extra) edgeLayer.append(edgeEl(e, [nodes.get(e.from), nodes.get(e.to)], true));
		for (const w of game.worlds) nodeLayer.append(worldEl(w, nodes.get(w.id)));
		clear(viewport, edgeLayer, nodeLayer);
		const xs = [...nodes.values()].map((p) => p.x);
		const ys = [...nodes.values()].map((p) => p.y);
		geom.bbox = { x0: Math.min(...xs) - HALF - 12, x1: Math.max(...xs) + 250, y0: Math.min(...ys) - TOP - 12, y1: Math.max(...ys) + BOTTOM + 12 };
	}

	function edgeEl(e, pts, extra = false) {
		const from = game.worldById.get(e.from);
		const to = game.worldById.get(e.to);
		// Skill-tree lines: straight out of the sign, across halfway between the rows, straight into
		// the next (through the layout's waypoints for a line that spans several rows); no arrowheads,
		// as the tree always reads one way. Snapped to the art-pixel grid.
		const q = (v) => Math.round(v / PX) * PX;
		const p = pts.map((r) => ({ x: q(r.x), y: q(r.y) }));
		let d;
		if (orient === 'tb') {
			d = `M${p[0].x},${p[0].y + BOTTOM}`;
			for (let i = 1; i < p.length; i++) {
				const mid = q((p[i - 1].y + p[i].y) / 2);
				const end = i === p.length - 1 ? p[i].y - TOP : p[i].y;
				d += ` V${mid} H${p[i].x} V${end}`;
			}
		} else {
			d = `M${p[0].x + 240},${p[0].y}`;
			for (let i = 1; i < p.length; i++) {
				const mid = q((p[i - 1].x + 240 + p[i].x) / 2);
				const end = i === p.length - 1 ? p[i].x - HALF - 6 : p[i].x;
				d += ` H${mid} V${p[i].y} H${end}`;
			}
		}
		const label = edgeLabel(e, from, to);
		const done = worldState(from) === 'done';
		const g = s(`g.edge.edge-${e.kind}${extra ? '.edge-extra' : ''}${done ? '.edge-done' : ''}`, { tabindex: 0, role: 'img', 'aria-label': label.text, dataset: { from: e.from, to: e.to } });
		g.append(s('path.edge-hit', { d }), s('path.edge-line', { d }));
		const show = (ev) => {
			const r = canvas.getBoundingClientRect();
			let x;
			let y;
			if (ev?.clientX) {
				x = ev.clientX - r.left;
				y = ev.clientY - r.top;
			} else {
				const b = g.getBoundingClientRect();
				x = b.left + b.width / 2 - r.left;
				y = b.top + b.height / 2 - r.top;
			}
			clear(tip, ...label.nodes);
			tip.hidden = false;
			const tw = tip.offsetWidth;
			tip.style.left = `${Math.max(8, Math.min(r.width - tw - 8, x - tw / 2))}px`;
			tip.style.top = `${Math.max(8, y - tip.offsetHeight - 14)}px`;
		};
		g.addEventListener('pointerenter', show);
		g.addEventListener('pointermove', show);
		g.addEventListener('focus', () => show());
		g.addEventListener('pointerleave', () => (tip.hidden = true));
		g.addEventListener('blur', () => (tip.hidden = true));
		return g;
	}

	function worldEl(w, p) {
		const st = worldStats(w);
		const state = worldState(w);
		const g = s(`a.world.state-${state}${selected === w ? '.selected' : ''}`, {
			href: href.world(w.id),
			transform: `translate(${p.x} ${p.y})`,
			'aria-label': t('map.world', { title: w.title, solved: st.solved, total: st.total }) + (state === 'ahead' ? `. ${t('map.waiting', { worlds: names(missingPrereqs(w)) })}` : ''),
			dataset: { world: w.id }
		});
		// The sign: a dark outline with stepped corners, a face lit on top and shaded below.
		const H = HALF;
		const P = PX;
		const stepped = (r) => `M${-r + P},${-r}H${r - P}V${-r + P}H${r}V${r - P}H${r - P}V${r}H${-r + P}V${r - P}H${-r}V${-r + P}H${-r + P}Z`;
		const sign = s('g.world-sign');
		sign.append(
			s('path.ws-ring', { d: stepped(H + 2 * P) }),
			s('path.ws-line', { d: stepped(H) }),
			s('rect.ws-lo', { x: -H + P, y: -H + P, width: 2 * H - 2 * P, height: 2 * H - 2 * P }),
			s('rect.ws-face', { x: -H + P, y: -H + P, width: 2 * H - 2 * P, height: 2 * H - 4 * P }),
			s('rect.ws-hi', { x: -H + P, y: -H + P, width: 2 * H - 2 * P, height: P })
		);
		g.append(sign);
		// The world's own icon on the sign (its number if it has none); a finished world's turns green.
		const art = WORLD_ICONS[w.id];
		const num = w.chapter ? `${w.chapter}` : String(w.mapIndex);
		if (art) {
			const pic = s('g.ws-pic', { transform: `translate(${-5 * P} ${-6 * P}) scale(${P})`, 'shape-rendering': 'crispEdges' });
			for (const part of art) pic.append(s('path', { d: part.d, fill: part.fill }));
			g.append(pic);
		} else if (state === 'done') g.append(s('path.ws-check', { d: PIXEL_ICONS.check, transform: `translate(${-4.5 * P} ${-5 * P}) scale(${P})`, 'shape-rendering': 'crispEdges' }));
		else g.append(s('text.world-num', { 'text-anchor': 'middle', dy: '0.3em', y: -P / 2 }, num));
		// The plank: the name, and a pip per level below it (its width from an estimate of the text's).
		const n = w.levels.length;
		const x0 = H + 2 * P;
		const lead = art ? num.length * 6 + 6 : 0; // the section number, before the name
		const pw = Math.max(w.title.length * 7.6 + 16 + lead, n * (PIP + 2) + 14);
		const label = s('text.world-label', { x: x0 + 8, y: -2 });
		if (art) label.append(s('tspan.world-sec', num + ' '));
		label.append(w.title);
		g.append(s('rect.ws-plank', { x: x0, y: -H + P, width: Math.round(pw), height: 2 * H - 2 * P }), label);
		w.levels.forEach((l, i) => {
			const ls = levelState(l);
			const skipped = skippedAhead(l);
			const dot = s(`rect.lvl.lvl-${ls}${skipped ? '.lvl-skipped' : ''}`, { x: x0 + 8 + i * (PIP + 2), y: 5, width: PIP, height: PIP, dataset: { level: l.id } });
			dot.append(s('title', `${t('map.level', { n: l.index, title: l.title })}${skipped ? ` · ${t('world.skipped')}` : ''}`));
			g.append(dot);
		});
		if (state === 'ahead') g.append(s('title', t('map.waiting', { worlds: names(missingPrereqs(w)) })));
		return g;
	}

	// ---- interaction ----------------------------------------------------------------------------
	svg.addEventListener('click', (e) => {
		const dot = e.target.closest('.lvl');
		if (dot) {
			e.preventDefault();
			go(href.level(dot.dataset.level));
			return;
		}
		if (moved) e.preventDefault();
	});

	svg.addEventListener('keydown', (e) => {
		const node = e.target.closest?.('.world');
		if (e.key === '+' || e.key === '=') zoomBy(1.2);
		else if (e.key === '-') zoomBy(1 / 1.2);
		else if (e.key === '0') fit(true);
		else if (node && e.key.startsWith('Arrow')) {
			e.preventDefault();
			const me = geom.nodes.get(node.dataset.world);
			const dir = { ArrowUp: [0, -1], ArrowDown: [0, 1], ArrowLeft: [-1, 0], ArrowRight: [1, 0] }[e.key];
			let best = null;
			let bestScore = Infinity;
			for (const [id, p] of geom.nodes) {
				const dx = p.x - me.x;
				const dy = p.y - me.y;
				const along = dx * dir[0] + dy * dir[1];
				if (along <= 1) continue;
				const across = Math.abs(dx * dir[1] - dy * dir[0]);
				const score = along + across * 2;
				if (score < bestScore) (bestScore = score), (best = id);
			}
			if (best) {
				const el = viewport.querySelector(`.world[data-world="${CSS.escape(best)}"]`);
				el.focus();
				reveal(best);
			}
		}
	});
	svg.addEventListener('focusin', (e) => {
		const node = e.target.closest?.('.world');
		if (node) {
			reveal(node.dataset.world);
			highlight(node.dataset.world);
		}
	});
	svg.addEventListener('focusout', () => highlight(null));
	svg.addEventListener('pointerover', (e) => {
		const node = e.target.closest?.('.world');
		highlight(node ? node.dataset.world : (selected?.id ?? null));
	});
	// A world's edges (useful ones are drawn only then) stand out while it is hovered or focused.
	function highlight(id) {
		for (const el of viewport.querySelectorAll('.edge')) el.classList.toggle('hl', !!id && (el.dataset.from === id || el.dataset.to === id));
		svg.classList.toggle('has-hl', !!id);
	}

	// Pan with a pointer drag; pinch / wheel to zoom.
	const pointers = new Map();
	let moved = false;
	let pinch = null;
	svg.addEventListener('pointerdown', (e) => {
		if (e.button !== 0) return;
		pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
		moved = false;
		if (pointers.size === 2) {
			const [a, b] = [...pointers.values()];
			pinch = { d: Math.hypot(a.x - b.x, a.y - b.y), k: view.k };
		}
	});
	svg.addEventListener('pointermove', (e) => {
		const prev = pointers.get(e.pointerId);
		if (!prev) return;
		const dx = e.clientX - prev.x;
		const dy = e.clientY - prev.y;
		if (!moved && Math.hypot(dx, dy) < 4) return;
		if (!moved) {
			svg.setPointerCapture(e.pointerId);
			svg.classList.add('panning');
		}
		moved = true;
		pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
		if (pointers.size === 2 && pinch) {
			const [a, b] = [...pointers.values()];
			const r = svg.getBoundingClientRect();
			zoomTo((pinch.k * Math.hypot(a.x - b.x, a.y - b.y)) / pinch.d, (a.x + b.x) / 2 - r.left, (a.y + b.y) / 2 - r.top);
		} else {
			view.x += dx;
			view.y += dy;
			apply();
		}
	});
	const up = (e) => {
		pointers.delete(e.pointerId);
		if (pointers.size < 2) pinch = null;
		svg.classList.remove('panning');
	};
	svg.addEventListener('pointerup', up);
	svg.addEventListener('pointercancel', up);
	svg.addEventListener(
		'wheel',
		(e) => {
			e.preventDefault();
			const r = svg.getBoundingClientRect();
			if (e.ctrlKey || e.metaKey || Math.abs(e.deltaY) > Math.abs(e.deltaX) * 2) zoomTo(view.k * Math.exp(-e.deltaY * (e.ctrlKey ? 0.01 : 0.0018)), e.clientX - r.left, e.clientY - r.top);
			else {
				view.x -= e.deltaX;
				view.y -= e.deltaY;
				apply();
			}
		},
		{ passive: false }
	);

	function zoomTo(k, cx, cy) {
		k = Math.max(0.2, Math.min(2.5, k));
		view.x = cx - ((cx - view.x) * k) / view.k;
		view.y = cy - ((cy - view.y) * k) / view.k;
		view.k = k;
		apply();
	}
	function zoomBy(f) {
		const r = svg.getBoundingClientRect();
		animate(() => zoomTo(view.k * f, r.width / 2, r.height / 2));
	}
	function animate(fn) {
		viewport.classList.add('animating');
		fn();
		setTimeout(() => viewport.classList.remove('animating'), 260);
	}
	function fit(anim = false) {
		const box = svg.getBoundingClientRect();
		// The panel floats over the map's right side on wide screens: fit the tree in what is left.
		const pr = panel.getBoundingClientRect();
		const covered = pr.width && pr.left > box.left + box.width / 2 ? box.right - pr.left : 0;
		const r = { width: box.width - covered - 32, height: box.height - 16 };
		const b = geom.bbox;
		// The whole tree in view, however small that makes it; zooming in is a scroll away.
		const k = Math.max(0.2, Math.min(1.1, Math.min(r.width / (b.x1 - b.x0), r.height / (b.y1 - b.y0))));
		const go = () => {
			view.k = k;
			view.x = 16 + r.width / 2 - ((b.x0 + b.x1) / 2) * k;
			view.y = 8 + r.height / 2 - ((b.y0 + b.y1) / 2) * k;
			apply();
		};
		anim ? animate(go) : go();
	}
	// Pans just enough to bring a world into view.
	function reveal(id) {
		const p = geom.nodes.get(id);
		const r = svg.getBoundingClientRect();
		const m = 80;
		const sx = view.x + p.x * view.k;
		const sy = view.y + p.y * view.k;
		let dx = 0;
		let dy = 0;
		if (sx < m) dx = m - sx;
		else if (sx > r.width - m) dx = r.width - m - sx;
		if (sy < m) dy = m - sy;
		else if (sy > r.height - m - 30) dy = r.height - m - 30 - sy;
		if (dx || dy) animate(() => ((view.x += dx), (view.y += dy), apply()));
	}

	function controls() {
		return h(
			'div.map-controls',
			h('button.icon', { type: 'button', title: t('map.zoomIn'), 'aria-label': t('map.zoomIn'), on: { click: () => zoomBy(1.25) } }, icon('plus')),
			h('button.icon', { type: 'button', title: t('map.zoomOut'), 'aria-label': t('map.zoomOut'), on: { click: () => zoomBy(0.8) } }, icon('minus')),
			h('button.icon', { type: 'button', title: t('map.fit'), 'aria-label': t('map.fit'), on: { click: () => fit(true) } }, icon('fit'))
		);
	}

	// ---- side panel ------------------------------------------------------------------------------
	function renderPanel() {
		if (!selected) {
			clear(
				panel,
				worldBanner('map'),
				h('h1.panel-title', game.title),
				// How to use the map, for screen readers only: it shows itself.
				h('p.sr-only', t('map.help')),
				game.gym.length ? h('div.panel-actions', h('a.btn', { href: href.gym() }, icon('gym', 16), t('map.gym'))) : null
			);
			return;
		}
		const w = selected;
		const st = worldStats(w);
		const state = worldState(w);
		const into = edgesInto(w);
		const of = (k) => into.filter((e) => e.kind === k).map((e) => game.worldById.get(e.from));
		const req = of('essential');
		const rec = of('recommended');
		const use = of('useful');
		const next = nextUnsolved(w);
		const startLevel = next ?? w.levels[0];
		const action = startLevel
			? h(
					'a.btn.primary',
					{ href: href.level(startLevel.id) },
					state === 'done' ? t('world.review') : st.solved ? t('world.continue') : t('world.start'),
					icon('arrowRight', 16)
				)
			: null;
		clear(
			panel,
			worldBanner(w.id),
			h('p.eyebrow', w.chapter ? t('world.follows', { section: w.chapter }) : t('map.title')),
			h('h1.panel-title', w.title),
			h('div.world-meta', h('span.progress-chip', t('world.progress', st)), state === 'done' ? h('span.done-chip', icon('check', 14), t('world.complete')) : null),
			req.length ? h('p.builds-on', worldLinks('world.buildsOn', req)) : null,
			rec.length ? h('p.also-useful', worldLinks('world.recommends', rec)) : null,
			use.length ? h('p.also-useful', worldLinks('world.alsoUseful', use)) : null,
			h(
				'div.panel-actions',
				action,
				w.lesson ? h('a.btn', { href: href.lesson(w.id) }, icon('book', 16), t('lesson.read')) : null,
				worldTopics(w).length ? h('a.btn', { href: href.gym(), on: { click: () => practise(w) } }, icon('gym', 16), t('gym.practise')) : null
			),
			w.intro ? renderMarkdown(w.intro) : null,
			h('h2.list-title', t('world.levels')),
			levelList(w)
		);
		prefetch(worldImports(w));
	}

	const refresh = () => {
		draw();
		renderPanel();
		apply();
	};
	draw();
	renderPanel();
	requestAnimationFrame(() => {
		fit();
		if (selected) {
			reveal(selected.id);
			highlight(selected.id);
		}
	});
	const ro = new ResizeObserver(() => {
		const before = orient;
		const rect = canvas.getBoundingClientRect();
		const want = pickOrient(rect);
		if (want !== before) {
			draw();
			fit();
		}
	});
	ro.observe(canvas);
	return { refresh, destroy: () => ro.disconnect() };
}

// Shared with the level view's level list.
export function levelList(w, current = null) {
	return h(
		'ol.level-list',
		w.levels.map((l) => {
			const st = levelState(l);
			const skipped = skippedAhead(l);
			return h(
				'li',
				h(
					`a.level-item.lvl-${st}${l === current ? '.current' : ''}`,
					{ href: href.level(l.id), 'aria-current': l === current ? 'page' : null },
					h('span.li-mark', { 'aria-hidden': 'true' }, st === 'done' || st === 'recheck' ? icon('check', 14) : String(l.index)),
					h('span.li-title', shownTitle(l)),
					st === 'recheck' ? h('span.tag.tag-warn', t('level.recheckBadge')) : null,
					skipped ? h('span.tag.tag-skip', { title: t('world.skippedTitle') }, t('world.skipped')) : null,
					st === 'next' ? h('span.tag.tag-next', t('world.next')) : null,
					h('span.sr-only', st === 'done' ? `(${t('map.legend.done')})` : '')
				)
			);
		})
	);
}

function worldLinks(key, worlds) {
	const [before, after] = t(key).split('{list}');
	const out = [before];
	worlds.forEach((w, i) => {
		if (i) out.push(i === worlds.length - 1 ? ' and ' : ', ');
		out.push(h('a', { href: href.world(w.id) }, w.title), w.chapter ? h('span.muted', ` (§${w.chapter})`) : null);
	});
	out.push(after);
	return out;
}

// The map as a skill tree: each world hangs from one prerequisite, the deepest of its essential
// ones (so every line drops one row); its other links are extras, shown on hover.
let treeCache = null;
function skillTree() {
	if (treeCache) return treeCache;
	const ids = game.worlds.map((w) => w.id);
	const shown = game.edges.filter((e) => e.display);
	const depth = new Map();
	const deep = (id, seen = new Set()) => {
		if (depth.has(id)) return depth.get(id);
		if (seen.has(id)) return 0;
		seen.add(id);
		const d = Math.max(-1, ...shown.filter((e) => e.kind === 'essential' && e.to === id).map((e) => deep(e.from, seen))) + 1;
		depth.set(id, d);
		return d;
	};
	const parentOf = new Map();
	for (const e of shown) {
		if (e.kind !== 'essential') continue;
		const best = parentOf.get(e.to);
		if (!best || deep(e.from) > deep(best.from)) parentOf.set(e.to, e);
	}
	const tree = [...parentOf.values()];
	const inTree = new Set(tree);
	treeCache = { ids, tree, extra: shown.filter((e) => !inTree.has(e)) };
	return treeCache;
}

// Whichever way round shows the whole tree largest in this canvas: top to bottom, or left to right.
let shape = null; // the layout's extent, in ranks and positions
function pickOrient(rect) {
	if (!shape) {
		const { ids, tree } = skillTree();
		const L = layout(ids, tree.map((e) => ({ from: e.from, to: e.to })));
		const ps = [...L.nodes.values()];
		const span = (f) => Math.max(...ps.map(f)) - Math.min(...ps.map(f));
		shape = { ranks: span((p) => p.rank), pos: span((p) => p.pos) };
	}
	const fit = (o) => {
		const sp = SPACING[o];
		const w = (o === 'tb' ? shape.pos * sp.pos : shape.ranks * sp.rank) + 180;
		const hgt = (o === 'tb' ? shape.ranks * sp.rank : shape.pos * sp.pos) + TOP + BOTTOM + 20;
		return Math.min(rect.width / w, rect.height / hgt);
	};
	return fit('lr') > fit('tb') ? 'lr' : 'tb';
}

const names = (ws) => {
	const n = ws.map((w) => w.title);
	return n.length > 1 ? `${n.slice(0, -1).join(', ')} and ${n.at(-1)}` : (n[0] ?? '');
};

function edgeLabel(e, from, to) {
	let text;
	const nodes = [];
	if (e.kind !== 'essential') {
		text = t(e.kind === 'useful' ? 'map.edgeUseful' : 'map.edgeRec', { from: from.title, to: to.title });
		nodes.push(h('p', text));
	} else if (e.items.length) {
		const what = e.items.map((x) => `\`${x}\``).join(', ');
		text = t('map.edge', { to: to.title, from: from.title, what: e.items.join(', ') });
		nodes.push(h('p', ...inline(t('map.edge', { to: to.title, from: from.title, what }))));
	} else {
		text = t('map.edgePlain', { from: from.title, to: to.title });
		nodes.push(h('p', text));
	}
	if (e.reason) {
		text += `. ${e.reason}`;
		nodes.push(h('p.muted', ...inline(e.reason)));
	}
	return { text, nodes };
}


export { names as worldNames };
