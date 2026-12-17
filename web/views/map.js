// World map: the worlds as an SVG DAG (layered layout from layout.js), their levels as dots
// around them, progress colours, pan / zoom, keyboard navigation, and a side panel with the
// selected world's introduction and level list.
import { h, s, icon, clear } from '../dom.js';
import { t } from '../i18n.js';
import { game, worldStats, worldState, levelState, skippedAhead, missingPrereqs, edgesInto, nextUnsolved, isSolved, worldImports } from '../game.js';
import { layout } from '../layout.js';
import { href, go } from '../router.js';
import { renderMarkdown, inline } from '../markdown.js';
import { prefetch } from '../lean.js';
import { shownTitle, worldTopics, practise } from '../gym.js';

const R = 30; // world circle radius
const RING = R + 13; // radius of the level dots
const SPACING = { tb: { rank: 150, pos: 178 }, lr: { rank: 200, pos: 140 } };

export function renderMap(main, selectedId, { setCrumbs }) {
	const selected = selectedId ? game.worldById.get(selectedId) : null;
	setCrumbs(selected ? [{ label: t('map.title'), href: href.map() }, { label: selected.title }] : [{ label: t('map.title') }]);

	const svg = s('svg.map-svg', { role: 'group', 'aria-label': t('map.title') });
	const viewport = s('g.viewport');
	svg.append(defs(), viewport);
	const tip = h('div.map-tip', { role: 'tooltip', hidden: true });
	const canvas = h('div.map-canvas', svg, tip, controls(), legend());
	const panel = h('aside.world-panel', { 'aria-live': 'polite' });
	const root = h('div.map-page', canvas, panel);
	clear(main, root);

	let orient = null;
	let geom = null; // { nodes: Map id -> {x, y}, bbox }
	const view = { x: 0, y: 0, k: 1 };
	const apply = () => viewport.setAttribute('transform', `translate(${view.x} ${view.y}) scale(${view.k})`);

	function draw() {
		const rect = canvas.getBoundingClientRect();
		orient = pickOrient(rect);
		const sp = SPACING[orient];
		const ids = game.worlds.map((w) => w.id);
		const shown = game.edges.filter((e) => e.display);
		const L = layout(ids, shown.map((e) => ({ from: e.from, to: e.to, kind: e.kind, edge: e })));
		const at = (p) => (orient === 'tb' ? { x: p.pos * sp.pos, y: p.rank * sp.rank } : { x: p.rank * sp.rank, y: p.pos * sp.pos });
		const nodes = new Map([...L.nodes].map(([id, p]) => [id, at(p)]));
		geom = { nodes };
		const edgeLayer = s('g.edges');
		const nodeLayer = s('g.nodes');
		for (const e of L.edges) edgeLayer.append(edgeEl(e.edge, e.points.map(at)));
		for (const w of game.worlds) nodeLayer.append(worldEl(w, nodes.get(w.id)));
		clear(viewport, edgeLayer, nodeLayer);
		const xs = [...nodes.values()].map((p) => p.x);
		const ys = [...nodes.values()].map((p) => p.y);
		geom.bbox = { x0: Math.min(...xs) - 90, x1: Math.max(...xs) + 90, y0: Math.min(...ys) - RING - 12, y1: Math.max(...ys) + RING + 44 };
	}

	function edgeEl(e, pts) {
		const from = game.worldById.get(e.from);
		const to = game.worldById.get(e.to);
		// Leave the world circles (and their level dots) clear at both ends.
		const gapAt = (a, b, d) => {
			const len = Math.hypot(b.x - a.x, b.y - a.y) || 1;
			return { x: a.x + ((b.x - a.x) * d) / len, y: a.y + ((b.y - a.y) * d) / len };
		};
		const p = pts.map((q) => ({ ...q }));
		p[0] = gapAt(pts[0], pts[1], RING + 8);
		p[p.length - 1] = gapAt(pts.at(-1), pts.at(-2), RING + 10);
		let d = `M${p[0].x},${p[0].y}`;
		for (let i = 1; i < p.length; i++) {
			const a = p[i - 1];
			const b = p[i];
			if (orient === 'tb') d += ` C${a.x},${(a.y + b.y) / 2} ${b.x},${(a.y + b.y) / 2} ${b.x},${b.y}`;
			else d += ` C${(a.x + b.x) / 2},${a.y} ${(a.x + b.x) / 2},${b.y} ${b.x},${b.y}`;
		}
		const label = edgeLabel(e, from, to);
		const done = worldState(from) === 'done';
		const g = s(`g.edge.edge-${e.kind}${done ? '.edge-done' : ''}`, { tabindex: 0, role: 'img', 'aria-label': label.text, dataset: { from: e.from, to: e.to } });
		g.append(s('path.edge-hit', { d }), s('path.edge-line', { d, 'marker-end': `url(#arrow-${e.kind}${done ? '-done' : ''})` }));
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
		g.append(s('circle.world-halo', { r: R + 7 }), s('circle.world-disc', { r: R }));
		// Progress arc.
		if (st.solved && st.solved < st.total) {
			const a = (2 * Math.PI * st.solved) / st.total;
			const x = Math.sin(a) * (R - 4);
			const y = -Math.cos(a) * (R - 4);
			g.append(s('path.world-arc', { d: `M0,${-(R - 4)} A${R - 4},${R - 4} 0 ${a > Math.PI ? 1 : 0} 1 ${x},${y}` }));
		}
		if (state === 'done') g.append(s('path.world-check', { d: 'M-9,1 L-3,7 L9,-6' }));
		else g.append(s('text.world-num', { 'text-anchor': 'middle', dy: '0.35em' }, w.chapter ? `${w.chapter}` : String(w.mapIndex)));
		// Level dots around the circle, starting at the top.
		const n = w.levels.length;
		w.levels.forEach((l, i) => {
			const a = (2 * Math.PI * i) / Math.max(n, 1) - Math.PI / 2 + (n > 1 ? 0 : 0);
			const ls = levelState(l);
			const skipped = skippedAhead(l);
			const dot = s(`circle.lvl.lvl-${ls}${skipped ? '.lvl-skipped' : ''}`, {
				cx: (Math.cos(a) * RING).toFixed(1),
				cy: (Math.sin(a) * RING).toFixed(1),
				r: 4.2,
				dataset: { level: l.id }
			});
			dot.append(s('title', `${t('map.level', { n: l.index, title: l.title })}${skipped ? ` · ${t('world.skipped')}` : ''}`));
			g.append(dot);
		});
		const label = s('text.world-label', { y: RING + 22, 'text-anchor': 'middle' }, w.title);
		g.append(label);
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
		k = Math.max(0.3, Math.min(2.5, k));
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
		// The legend sits over the bottom of the canvas: keep the map above it.
		const r = { width: box.width, height: box.height - (canvas.querySelector('.map-legend')?.offsetHeight ?? 0) - 12 };
		const b = geom.bbox;
		// Fit the width, but stay legible; a tall map then starts at its top.
		const k = Math.max(0.62, Math.min(1.1, Math.min(r.width / (b.x1 - b.x0), (b.y1 - b.y0) * 0.5 < r.height ? r.height / (b.y1 - b.y0) : Infinity) * 0.96));
		const go = () => {
			view.k = k;
			view.x = r.width / 2 - ((b.x0 + b.x1) / 2) * k;
			view.y = r.height / 2 - ((b.y0 + b.y1) / 2) * k;
			// A tall map (portrait) starts at its top rather than shrunk to illegibility.
			if ((b.y1 - b.y0) * k > r.height) view.y = 16 - b.y0 * k;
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
				h('h1.panel-title', game.title),
				h('p.muted', t('world.select')),
				h('p.muted.small', t('map.help')),
				game.gym.length ? h('div.panel-actions', h('a.btn', { href: href.gym() }, icon('gym', 16), t('map.gym'))) : null
			);
			return;
		}
		const w = selected;
		const st = worldStats(w);
		const state = worldState(w);
		const missing = missingPrereqs(w);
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
			h('p.eyebrow', w.chapter ? t('world.follows', { section: w.chapter }) : t('map.title')),
			h('h1.panel-title', w.title),
			h('div.world-meta', h('span.progress-chip', t('world.progress', st)), state === 'done' ? h('span.done-chip', icon('check', 14), t('world.complete')) : null),
			req.length ? h('p.builds-on', worldLinks('world.buildsOn', req)) : null,
			rec.length ? h('p.also-useful', worldLinks('world.recommends', rec)) : null,
			use.length ? h('p.also-useful', worldLinks('world.alsoUseful', use)) : null,
			missing.length ? h('p.notice', icon('info', 16), h('span', t('world.requires', { worlds: names(missing) }))) : null,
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

// Top to bottom reads best for a deep, narrow graph; a tiny game on a wide screen goes left to right.
function pickOrient(rect) {
	return rect.width > rect.height * 1.6 && game.worlds.length <= 6 ? 'lr' : 'tb';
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

function defs() {
	const marker = (id, cls) =>
		s('marker', { id, viewBox: '0 0 10 10', refX: 8, refY: 5, markerWidth: 7, markerHeight: 7, orient: 'auto-start-reverse' }, s(`path.${cls}`, { d: 'M1,1 L9,5 L1,9 z' }));
	return s(
		'defs',
		marker('arrow-essential', 'arrow'),
		marker('arrow-essential-done', 'arrow-done'),
		marker('arrow-recommended', 'arrow-rec'),
		marker('arrow-recommended-done', 'arrow-rec'),
		marker('arrow-useful', 'arrow-rec'),
		marker('arrow-useful-done', 'arrow-rec')
	);
}

function legend() {
	const item = (cls, label) => h('li', s('svg', { width: 16, height: 16, viewBox: '-8 -8 16 16', 'aria-hidden': 'true' }, s(`circle.${cls}`, { r: 6 })), label);
	return h(
		'ul.map-legend',
		item('lg-done', t('map.legend.done')),
		item('lg-progress', t('map.legend.progress')),
		item('lg-open', t('map.legend.open')),
		item('lg-ahead', t('map.legend.ahead')),
		h('li', s('svg', { width: 22, height: 10, 'aria-hidden': 'true' }, s('path.lg-req', { d: 'M1,5 H21' })), t('map.legend.essential')),
		h('li', s('svg', { width: 22, height: 10, 'aria-hidden': 'true' }, s('path.lg-rec', { d: 'M1,5 H21' })), t('map.legend.recommended')),
		h('li', s('svg', { width: 22, height: 10, 'aria-hidden': 'true' }, s('path.lg-use', { d: 'M1,5 H21' })), t('map.legend.useful'))
	);
}

export { names as worldNames };
