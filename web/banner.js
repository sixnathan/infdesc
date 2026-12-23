// A small pixel landscape at the top of a world's panel: one of a few kinds of place (meadow,
// mountains, lake, forest), laid out from the world's id so that each world has its own, with the
// a scene of the world's idea (banner-scenes.js). Drawn on a canvas at one art pixel per 3 CSS pixels, with the
// background's colour ramps and the same ordered dithering; redrawn when the theme or width changes.
import { DAY, NIGHT } from './scene.js';
import { SCENES, COLOURS, isLight, helpers } from './banner-scenes.js';

const PX = 3; // CSS pixels per art pixel
const HEIGHT = 34; // art pixels
const FLOWERS = ['#e8d36a', '#f2f0e4', '#e59a9a', '#b9a5e0'];

// A small deterministic random generator from a string.
function rng(seed) {
	let h = 2166136261;
	for (const c of seed) h = Math.imul(h ^ c.charCodeAt(0), 16777619);
	return () => {
		h = Math.imul(h ^ (h >>> 15), 2246822507);
		h = Math.imul(h ^ (h >>> 13), 3266489909);
		return ((h ^= h >>> 16) >>> 0) / 4294967296;
	};
}
const BAYER = [0, 8, 2, 10, 12, 4, 14, 6, 3, 11, 1, 9, 15, 7, 13, 5].map((v) => (v + 0.5) / 16);

function draw(canvas, id) {
	const W = canvas.width;
	const H = HEIGHT;
	const night = document.documentElement.classList.contains('dark');
	const [SKY, LAND, LIGHT] = (night ? NIGHT : DAY).map((r) => r.map(hex));
	const ctx = canvas.getContext('2d');
	const img = ctx.createImageData(W, H);
	const set = (x, y, c) => {
		if (x < 0 || y < 0 || x >= W || y >= H) return;
		const i = (y * W + x) * 4;
		img.data[i] = c[0];
		img.data[i + 1] = c[1];
		img.data[i + 2] = c[2];
		img.data[i + 3] = 255;
	};
	// A lightness 0..1 on a ramp, dithered between neighbours.
	const tone = (ramp, l, x, y) => ramp[Math.max(0, Math.min(7, Math.floor(l * 7 + BAYER[(y & 3) * 4 + (x & 3)])))];

	const r = rng(id);
	const scene = SCENES[id];
	const kinds = ['meadow', 'mountains', 'lake', 'forest'];
	const pick = kinds[Math.floor(r() * 4)];
	const kind = scene?.kind ?? pick;
	const phase = [r() * 9, r() * 9, r() * 9, r() * 9];
	const wave = (x, k, a, f) => a * (Math.sin(x * f + phase[k]) + 0.5 * Math.sin(x * f * 2.3 + phase[k + 1]));

	// Sky, lighter towards the horizon.
	for (let y = 0; y < H; y++)
		for (let x = 0; x < W; x++) set(x, y, tone(SKY, night ? 0.2 + 0.55 * (y / H) : 0.5 + 0.5 * (y / H), x, y));
	// Sun or moon.
	const sx = Math.floor(W * (scene?.sun ?? 0.12 + r() * 0.3));
	const sy = scene?.sunY ?? 8;
	for (let y = -4; y <= 4; y++)
		for (let x = -4; x <= 4; x++) {
			const d = Math.hypot(x, y);
			if (d > 4.2) continue;
			if (night && Math.hypot(x - 2, y + 1) < 3.6) continue; // crescent
			set(sx + x, sy + y, LIGHT[night ? 7 : d < 2.5 ? 7 : 5]);
		}

	// Stars, or clouds.
	if (night) {
		for (let i = 0; i < W / 6; i++) set(Math.floor(r() * W), Math.floor(r() * H * 0.6), LIGHT[r() > 0.8 ? 7 : 5]);
	} else {
		for (let c = 0; c < 2 + Math.floor(r() * 2); c++) {
			const cx = Math.floor(r() * W);
			const cy = 4 + Math.floor(r() * 8);
			// Three puffs on a flat base, lit on top.
			const len = 7 + Math.floor(r() * 7);
			const puffs = [[-len * 0.45, 2.6], [0, 3.6], [len * 0.45, 2.4]];
			for (let y = -5; y <= 1; y++)
				for (let x = -len; x <= len; x++) {
					const inside = puffs.some(([px, pr]) => Math.hypot(x - px, (y - 1) * 1.15) < pr) || (y >= 0 && y <= 1 && Math.abs(x) < len - 1);
					const above = puffs.some(([px, pr]) => Math.hypot(x - px, y * 1.15) < pr);
					if (inside) set(cx + x, cy + y, LIGHT[above ? 6 : 7]);
				}
		}
	}
	// Far ridge, then near ground.
	const farTop = (x) => Math.round((kind === 'mountains' ? 13 : 17) + wave(x, 0, kind === 'mountains' ? 5 : 2.2, 0.09));
	const peak = (x) => {
		if (kind !== 'mountains') return farTop(x);
		const p = Math.abs(((x + phase[2] * 9) % 26) - 13); // sharp peaks
		return Math.round(6 + p * 0.75 + wave(x, 1, 1, 0.3));
	};
	const nearTop = (x) => Math.round((kind === 'lake' ? 27 : 24) + wave(x, 2, scene ? 1 : kind === 'meadow' ? 2.6 : 1.6, 0.07));
	for (let x = 0; x < W; x++) {
		const pt = peak(x);
		for (let y = pt; y < H; y++) {
			let l = night ? 0.7 : 0.75;
			if (kind === 'mountains' && y < pt + 4 && y < 15) l = night ? 0.85 : 1; // snow caps
			set(x, y, tone(kind === 'mountains' && y < pt + 4 && y < 15 ? LIGHT : LAND, kind === 'mountains' && y < pt + 4 && y < 15 ? (night ? 0.55 : 0.95) : l - (y === pt ? -0.1 : 0), x, y));
		}
	}
	// The lake: the sky again, in streaks.
	if (kind === 'lake') {
		for (let y = 22; y < H; y++)
			for (let x = 0; x < W; x++) {
				const streak = Math.sin(x * 0.7 + y * 3.1 + phase[3]) > 0.85 ? 0.15 : 0;
				set(x, y, tone(SKY, (night ? 0.3 : 0.6) + streak - (y - 22) * 0.015, x, y));
			}
		for (let y = 22; y < H; y += 2) set(sx + ((y * 7) % 3) - 1, y, LIGHT[night ? 5 : 7]); // the sun's glint
	}
	for (let x = 0; x < W; x++) {
		const nt = nearTop(x);
		for (let y = nt; y < H; y++) set(x, y, tone(LAND, (night ? 0.45 : 0.45) + (y === nt ? 0.12 : 0) - (y - nt) * 0.01, x, y));
	}
	// Pines.
	if (kind === 'forest' || kind === 'mountains') {
		for (let x = 2; x < W - 20; x += 4 + Math.floor(r() * 5)) {
			const base = nearTop(x) + 1;
			const tall = 6 + Math.floor(r() * 6);
			for (let u = 0; u < tall; u++) {
				const hw = Math.floor(((tall - u) % 4) * 0.5 + (tall - u) * 0.18);
				for (let dx = -hw; dx <= hw; dx++) set(x + dx, base - u - 1, tone(LAND, (night ? 0.2 : 0.2) + (dx < 0 ? 0.08 : 0), x + dx, base - u));
			}
		}
	}
	// Flowers in the meadow.
	if (kind === 'meadow' || kind === 'lake') {
		for (let i = 0; i < W / (scene ? 9 : 3); i++) {
			const x = Math.floor(r() * (W - 22));
			const y = nearTop(x) + 1 + Math.floor(r() * (H - nearTop(x) - 1));
			set(x, y, hex(FLOWERS[Math.floor(r() * FLOWERS.length)]).map((v) => (night ? v * 0.45 : v)));
		}
	}
	// The world's scene.
	if (scene) {
		const cache = {};
		const colour = (k) =>
			(cache[k] ??= hex(COLOURS[k] ?? '#ff00ff').map((v) => (night && !isLight(k) ? Math.round(v * 0.55) : v)));
		const px = (x, y, k) => set(Math.round(x), Math.round(y), colour(k));
		scene.draw({ W, H, g: (x) => nearTop(Math.max(0, Math.min(W - 1, Math.round(x)))), px, ...helpers(px) });
	}
	ctx.putImageData(img, 0, 0);
}

function hex(s) {
	return [1, 3, 5].map((i) => parseInt(s.slice(i, i + 2), 16));
}

/** The banner for a world (by id), as an element that sizes itself to its container's width. */
export function worldBanner(id) {
	const canvas = document.createElement('canvas');
	canvas.className = 'panel-banner';
	canvas.setAttribute('aria-hidden', 'true');
	canvas.height = HEIGHT;
	canvas.style.height = `${HEIGHT * PX}px`;
	const redraw = () => {
		if (!canvas.isConnected) return;
		const w = Math.max(40, Math.round(canvas.clientWidth / PX));
		if (w !== canvas.width || redraw.theme !== document.documentElement.className) {
			canvas.width = w;
			redraw.theme = document.documentElement.className;
			draw(canvas, id);
		}
	};
	const ro = new ResizeObserver(() => (canvas.isConnected ? redraw() : ro.disconnect()));
	ro.observe(canvas);
	const mo = new MutationObserver(() => (canvas.isConnected ? redraw() : mo.disconnect()));
	mo.observe(document.documentElement, { attributes: true, attributeFilter: ['class'] });
	return canvas;
}
