// What stands in each world's banner (banner.js): a small scene of the world's idea. Induction is a
// row of falling dominoes, quantifiers a flock with one black sheep, modular arithmetic a clock tower,
// a series a cairn of ever smaller stones, and so on.
//
// Each scene has the kind of place it stands in (meadow, mountains, lake, forest) and a draw function
// given a small API in art pixels (y down): W, H; g(x), the top of the ground at x; px(x, y, key) for
// one pixel of a colour from COLOURS; rect, line, spr (ASCII sprites, bottom row at y), digit.

export const COLOURS = {
	k: '#2a1d14', // ink
	W: '#4a2c17', w: '#8d5526', t: '#c58542', T: '#e6b071', // wood, dark to light
	L: '#fbf6e9', l: '#d9d2c3', s: '#9a9488', S: '#5f5a53', // white, light grey, stone
	r: '#c2473b', R: '#7a2c33', o: '#e58a45', y: '#f2c14e', // red, dark red, orange, gold
	g: '#2f5a22', G: '#5f9a3e', h: '#9ccf6a', // leaves
	b: '#4f82bd', B: '#2f5f99', c: '#a9cbe8', // water
	p: '#6d4bb8', P: '#b39ae6', m: '#e79aa4', // purple, lilac, pink
	Y: '#ffe98a' // a light: stays bright at night
};
const LIGHTS = new Set(['Y']);
export const isLight = (key) => LIGHTS.has(key);

const DIGITS = ['###,#.#,#.#,#.#,###', '.#.,##.,.#.,.#.,###', '###,..#,###,#..,###', '###,..#,###,..#,###', '#.#,#.#,###,..#,..#', '###,#..,###,..#,###', '###,#..,###,#.#,###', '###,..#,..#,.#.,.#.', '###,#.#,###,#.#,###', '###,#.#,###,..#,###'].map((d) => d.split(','));

/** Drawing helpers over px. */
export function helpers(px) {
	const rect = (x, y, w, h, k) => {
		for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) px(x + i, y + j, k);
	};
	const line = (x0, y0, x1, y1, k) => {
		const n = Math.max(Math.abs(x1 - x0), Math.abs(y1 - y0), 1);
		for (let i = 0; i <= n; i++) px(Math.round(x0 + ((x1 - x0) * i) / n), Math.round(y0 + ((y1 - y0) * i) / n), k);
	};
	// An ASCII sprite whose bottom row is at y; '.' is transparent. flip mirrors it left to right.
	const spr = (x, y, rows, { flip = false, map = null, scale = 1 } = {}) => {
		rows.forEach((row, j) => {
			[...row].forEach((c, i) => {
				if (c === '.') return;
				const X = (flip ? row.length - 1 - i : i) * scale;
				const Y = (rows.length - 1 - j) * scale;
				for (let a = 0; a < scale; a++) for (let b = 0; b < scale; b++) px(x + X + a, y - Y - b, map?.[c] ?? c);
			});
		});
	};
	const digit = (x, y, n, k) => DIGITS[n].forEach((row, j) => [...row].forEach((c, i) => c === '#' && px(x + i, y + j, k)));
	const ellipse = (cx, cy, rx, ry, k, outline = false) => {
		for (let y = -ry; y <= ry; y++)
			for (let x = -rx; x <= rx; x++) {
				const d = (x * x) / (rx * rx) + (y * y) / (ry * ry);
				if (outline ? d <= 1 && d > 1 - 2.2 / Math.min(rx, ry * 2) : d <= 1) px(cx + x, cy + y, k);
			}
	};
	return { rect, line, spr, digit, ellipse };
}

const SHEEP = ['.llll..', 'LLLLLkk', 'LLLLLLk', '.LLLL..', '.k..k..'];
const PINE = ['..g..', '.ggg.', '.gGg.', 'ggGgg', '.ggg.', 'gggGg', 'ggggg', '..W..'];
const HOUSE = ['...R...', '..RrR..', '.RrrrR.', 'RrrrrrR', '.LLLLL.', '.LkLYL.', '.LkLLL.'];
const ROUND_TREE = ['.GhG.', 'GGrGG', 'GrGGG', '.GGG.', '..W..'];

export const SCENES = {
	// An anvil and hammer: where the tools are made.
	tutorial: {
		kind: 'meadow',
		draw({ W, g, spr, line, px }) {
			const x = Math.floor(W / 2) - 6;
			const b = g(x + 6) + 1;
			spr(x, b, ['SSSSSSSSSSSS', '.SllllllllSS', '...SSSSSS...', '....SSSS....', '...SSSSSS...', '..SSSSSSSS..']);
			line(x + 15, b, x + 19, b - 7, 'w');
			spr(x + 17, b - 7, ['SSS', 'SSS']);
			for (const [dx, dy] of [[-2, -9], [1, -11], [4, -10], [7, -12], [-4, -12]]) px(x + 6 + dx, b + dy, 'Y');
		}
	},
	// Two lighthouses: one lit, one dark. True and false.
	propositional: {
		kind: 'lake',
		draw({ W, spr, px }) {
			const tower = ['..kk..', '.kYYk.', '.kkkk.', '..LL..', '..rr..', '..LL..', '.rrrr.', '.LLLL.', '.rrrr.', '.LLLL.', 'rrrrrr', 'SSSSSS', 'SSSSSS'];
			const a = Math.floor(W * 0.3);
			const c = Math.floor(W * 0.62);
			spr(a, 26, tower);
			spr(c, 26, tower, { map: { Y: 'S' } });
			for (let d = 1; d < 22; d++) for (let e = -Math.floor(d * 0.2); e <= Math.floor(d * 0.2); e++) if ((d + e) % 2 === 0) px(a + 2 - d, 15 + e, 'Y');
		}
	},
	// A flock of sheep, and one black sheep: for all, and there exists.
	quantifiers: {
		kind: 'meadow',
		draw({ W, g, spr }) {
			const xs = [0.1, 0.22, 0.36, 0.5, 0.64, 0.77].map((f) => Math.floor(W * f));
			xs.forEach((x, i) => spr(x, g(x + 3) + 2 + (i % 2), SHEEP, { flip: i % 3 === 1, map: i === 3 ? { L: 'S', l: 'S' } : null }));
		}
	},
	// A tree on the shore and the same tree in the water: two sides that agree.
	equivalence: {
		kind: 'lake',
		draw({ W, spr }) {
			for (const f of [0.22, 0.5, 0.74]) {
				const x = Math.floor(W * f);
				spr(x, 21, PINE);
				spr(x, 30, [...PINE].reverse(), { map: { g: 'B', G: 'b', W: 'B' } });
			}
		}
	},
	// A number line: a rail with posts, every one numbered.
	numbers: {
		kind: 'meadow',
		draw({ W, rect, digit }) {
			rect(4, 25, W - 8, 1, 'W');
			for (let i = 0, x = 6; x < W - 6; i++, x += 12) {
				rect(x, 22, 2, 8, 'w');
				digit(x - 1, 15, i % 10, 'W');
			}
		}
	},
	// A loop of rope on the grass, with a few things inside it.
	sets: {
		kind: 'meadow',
		draw({ W, ellipse, spr }) {
			const cx = Math.floor(W / 2);
			ellipse(cx, 28, 28, 5, 'W', true);
			spr(cx - 18, 30, ['..g..', '.rrr.', 'rrLrr', 'rrrrr', '.rrr.']);
			spr(cx - 7, 29, ['.mmmm.', 'mmLLmm', 'mmmmmm', '..ll..', '..ll..']);
			spr(cx + 4, 30, ['.sss.', 'sslss', 'sssss']);
			spr(cx + 13, 29, ['..y..', '.yyy.', 'yyYyy', '.yyy.', '..y..']);
		}
	},
	// Two ponds that overlap, with lilies where they meet.
	'set-operations': {
		kind: 'meadow',
		draw({ W, ellipse, px }) {
			const cx = Math.floor(W / 2);
			ellipse(cx - 11, 28, 17, 4, 'b');
			ellipse(cx + 11, 28, 17, 4, 'B');
			for (let y = 24; y <= 32; y++)
				for (let x = cx - 6; x <= cx + 6; x++) {
					const a = ((x - cx + 11) / 17) ** 2 + ((y - 28) / 4) ** 2 <= 1;
					const b = ((x - cx - 11) / 17) ** 2 + ((y - 28) / 4) ** 2 <= 1;
					if (a && b) px(x, y, 'c');
				}
			ellipse(cx - 11, 28, 17, 4, 'c', true);
			ellipse(cx + 11, 28, 17, 4, 'c', true);
			for (const [x, y] of [[-2, 27], [2, 29], [0, 28], [-1, 29]]) px(cx + x, y, 'G');
		}
	},
	// A windmill: grain in, flour out.
	functions: {
		kind: 'meadow',
		draw({ W, g, spr, line, rect }) {
			const x = Math.floor(W / 2);
			const b = g(x) + 1;
			spr(x - 3, b, ['..RR..', '.RRRR.', '.LLLL.', '.LLLL.', 'LLkkLL', 'LLLLLL', 'LLLLLL', 'LLLLLL', 'LLLLLL', 'LLLkLL', 'LLLkLL']);
			const hx = x;
			const hy = b - 10;
			line(hx - 8, hy - 8, hx + 8, hy + 8, 'w');
			line(hx - 8, hy + 8, hx + 8, hy - 8, 'w');
			for (const [sx, sy] of [[-7, -6], [5, -8], [-8, 4], [6, 6]]) rect(hx + sx, hy + sy, 2, 2, 'T');
			spr(x - 20, b, ['.ttt.', 'tTyTt', 'ttttt', 'ttttt']);
			spr(x + 14, b, ['.LLL.', 'LLlLL', 'LLLLL', 'LLLLL']);
		}
	},
	// Nests on posts, each bird in its own nest; one nest left over.
	injections: {
		kind: 'meadow',
		draw({ W, rect, spr }) {
			for (let i = 0; i < 4; i++) {
				const x = Math.floor(W * (0.18 + i * 0.18));
				rect(x + 2, 21, 2, 10, 'w');
				spr(x - 1, 21, ['t.tt.tt', '.ttttt.']);
				if (i !== 2) spr(x, 18, ['.kk..', 'kokkk', '.kk..'].map((r) => r.replace(/o/g, 'y')));
			}
		}
	},
	// Stepping stones across a stream, numbered from 0, and a frog on its way.
	peano: {
		kind: 'meadow',
		draw({ W, rect, ellipse, digit, spr }) {
			rect(0, 26, W, 5, 'b');
			rect(0, 26, W, 1, 'c');
			for (let i = 0; i < 6; i++) {
				const x = 8 + i * Math.floor((W - 16) / 6);
				ellipse(x + 3, 28, 4, 1, 'l');
				digit(x + 2, 19, i, 'W');
				if (i === 2) spr(x + 1, 27, ['.G.G.', 'GGGGG']);
			}
		}
	},
	// Dominoes: the first ones have fallen, the next is falling, the rest stand.
	induction: {
		kind: 'meadow',
		draw({ W, spr }) {
			const up = ['kkkk', 'kLLk', 'kLkk', 'kLLk', 'kkkk', 'kLLk', 'kkLk', 'kLLk', 'kkkk'];
			const tilt = ['...kkkk', '..kLLk.', '..kLkk.', '.kLLk..', '.kkkk..', '.kLLk..', 'kkLk...', 'kLLk...', 'kkkk...'];
			const down = ['.......kkk', '....kkkLLk', '..kkLkkLkk', 'kkLLkkLLk.', 'kLLkkkkk..', 'kkkk......'];
			let x = 6;
			for (let i = 0; i < 12 && x < W - 6; i++) {
				if (i < 3) (spr(x, 31, down), (x += 9));
				else if (i === 3) (spr(x, 31, tilt), (x += 8));
				else (spr(x, 31, up), (x += 7));
			}
		}
	},
	// A stone staircase up the hill, a flag at the top.
	'strong-induction': {
		kind: 'mountains',
		draw({ W, rect, line }) {
			const x0 = Math.floor(W * 0.2);
			let i = 0;
			for (; i < 8; i++) {
				const x = x0 + i * 6;
				const top = 30 - (i + 1) * 2;
				rect(x, top, 6, 34 - top, 's');
				rect(x, top, 6, 1, 'l');
				rect(x + 5, top, 1, 34 - top, 'S');
			}
			const fx = x0 + i * 6 - 3;
			line(fx, 13, fx, 5, 'W');
			rect(fx + 1, 5, 4, 3, 'r');
		}
	},
	// Cottages joined by paths: who is related to whom.
	relations: {
		kind: 'meadow',
		draw({ W, spr, line }) {
			const at = [[0.18, 27], [0.48, 23], [0.76, 29]].map(([f, y]) => [Math.floor(W * f), y]);
			line(at[0][0] + 3, at[0][1] + 1, at[1][0] + 3, at[1][1] + 1, 'T');
			line(at[1][0] + 3, at[1][1] + 1, at[2][0] + 3, at[2][1] + 1, 'T');
			line(at[0][0] + 3, at[0][1] + 2, at[2][0] + 3, at[2][1] + 2, 'T');
			for (const [x, y] of at) spr(x, y, HOUSE);
		}
	},
	// A field fenced into plots, each with its own crop: a partition.
	'equivalence-relations': {
		kind: 'meadow',
		draw({ W, rect, px }) {
			const crops = ['y', 'G', 'm', 'w'];
			const cuts = [4, Math.floor(W * 0.3), Math.floor(W * 0.52), Math.floor(W * 0.76), W - 4];
			for (let p = 0; p < 4; p++) {
				for (let y = 25; y < 33; y++)
					for (let x = cuts[p] + 1; x < cuts[p + 1]; x++) if ((x + (y % 2)) % 2 === 0 || y % 3 === 0) px(x, y, crops[p]);
				rect(cuts[p], 23, 1, 10, 'W');
			}
			rect(cuts[4], 23, 1, 10, 'W');
			rect(4, 24, W - 8, 1, 'w');
		}
	},
	// An open chest with three gems: a set you can count.
	'finite-sets': {
		kind: 'forest',
		draw({ W, g, spr }) {
			const x = Math.floor(W / 2) - 6;
			spr(x, g(x) + 2, ['.WWWWWWWWWW.', 'WtttttttttW.', 'WWWWWWWWWWWW', 'WyyPyypyyrW.', 'WtttyytttttW', 'WtttttttttWW', 'WWWWWWWWWWW.']);
		}
	},
	// Numbered posts along a road, smaller and smaller, without end.
	countable: {
		kind: 'meadow',
		draw({ W, rect, digit, px }) {
			let x = 8;
			for (let i = 1; i <= 9 && x < W - 8; i++) {
				const h = Math.max(3, 12 - i);
				rect(x, 30 - h, 2, h, 'w');
				if (h >= 7) digit(x - 1, 30 - h - 6, i, 'W');
				x += Math.max(5, 16 - i * 1.5);
			}
			for (let d = 0; d < 3; d++) px(Math.round(x) + d * 2, 27, 'W');
		}
	},
	// Thirteen apples into three baskets: four each, one left over.
	division: {
		kind: 'meadow',
		draw({ W, spr, px }) {
			for (let i = 0; i < 3; i++) {
				const x = Math.floor(W * (0.18 + i * 0.22));
				spr(x, 31, ['..g....g..', '.rr.rr.rr.', 'rrrrrrrrrr', 'WWWWWWWWWWW', '.wTwTwTwTw.', '.wwwwwwwww.', '..wTwTwTw..', '...wwwww...']);
			}
			spr(Math.floor(W * 0.84), 31, ['.g.', 'rrr', 'rrr']);
		}
	},
	// Crystals growing out of a rock: they don't break into smaller pieces.
	primes: {
		kind: 'mountains',
		draw({ W, spr }) {
			const x = Math.floor(W / 2) - 19;
			spr(x, 32, ['.......P...........', '......PpP....P.....', '.....PpLp...PpP....', '..P..PppP..PpLpP...', '.PpP.PppP..PpppP.P.', '.PLp.PppP.PppppPPpP', 'SSSSSSSSSSSSSSSSSSS', '.SSSSSSSSSSSSSSSSS.'], { scale: 2 });
		}
	},
	// A clock tower: after twelve, back to one.
	modular: {
		kind: 'meadow',
		draw({ W, g, spr }) {
			const x = Math.floor(W / 2) - 5;
			spr(x, g(x + 5) + 1, [
				'.....r.....',
				'....rrr....',
				'...rrrrr...',
				'..rrrrrrr..',
				'.sssssssss.',
				'.ssLLLLLss.',
				'.sLLLkLLLs.',
				'.sLLLkLLLs.',
				'.sLLLkkkLs.',
				'.sLLLLLLLs.',
				'.ssLLLLLss.',
				'.sssssssss.',
				'.sssSsSsss.',
				'.sssssssss.',
				'.ssssSssss.',
				'.sssssssss.',
				'.sssSSSsss.',
				'.sssSkSsss.',
				'.sssSkSsss.'
			]);
		}
	},
	// An orchard in rows: count the trees row by row.
	counting: {
		kind: 'meadow',
		draw({ W, spr }) {
			for (const [y, n] of [[22, 9], [27, 8], [32, 7]])
				for (let i = 0; i < n; i++) spr(Math.floor(((i + 0.5) * W) / n) - 2 + (y === 27 ? 3 : 0), y, ROUND_TREE);
		}
	},
	// Bunting: red, white, red, white.
	'alternating-sums': {
		kind: 'meadow',
		draw({ W, rect, line, px }) {
			rect(6, 12, 2, 20, 'w');
			rect(W - 8, 12, 2, 20, 'w');
			line(8, 13, W - 9, 13, 'W');
			for (let x = 10, i = 0; x < W - 12; x += 7, i++) {
				const k = i % 2 ? 'L' : 'r';
				for (let d = 0; d < 4; d++) for (let e = d; e < 5 - d; e++) px(x + e, 14 + d, k);
			}
		}
	},
	// A balance: the heavier side goes down.
	inequalities: {
		kind: 'meadow',
		draw({ W, rect, line, spr }) {
			const x = Math.floor(W / 2);
			rect(x - 1, 14, 2, 17, 'W');
			rect(x - 4, 30, 8, 2, 'W');
			line(x - 14, 19, x + 14, 11, 'w');
			line(x - 14, 19, x - 14, 22, 'k');
			line(x + 14, 11, x + 14, 14, 'k');
			spr(x - 18, 24, ['.SSS.', 'SSSSS', 'SSSSS', 'ttttttttt'].map((r, i) => (i === 3 ? r : '..' + r)));
			spr(x + 11, 16, ['..s..', 'ttttttt']);
		}
	},
	// A road to the horizon, the sun where it ends.
	convergence: {
		kind: 'meadow',
		sun: 0.5,
		sunY: 15,
		draw({ W, H, px }) {
			const cx = Math.floor(W / 2);
			for (let y = 19; y < H; y++) {
				const half = (y - 19) * 2.2;
				for (let x = Math.ceil(cx - half); x <= cx + half; x++) px(x, y, Math.abs(x - cx) < 1 && y % 3 === 0 ? 'L' : 'T');
			}
		}
	},
	// A cairn: each stone smaller than the one below, the pile never taller than its bound.
	series: {
		kind: 'mountains',
		draw({ W, rect, px }) {
			const x = Math.floor(W / 2);
			let y = 31;
			for (const [w, h] of [[16, 3], [12, 3], [9, 2], [7, 2], [5, 2], [3, 1], [2, 1]]) {
				const x0 = x - Math.floor(w / 2);
				rect(x0 + 1, y - h + 1, w - 2, h, 's');
				rect(x0, y - h + 2, w, Math.max(1, h - 2), 's');
				rect(x0 + 1, y - h + 1, w - 2, 1, 'l');
				rect(x0 + 1, y, w - 2, 1, 'S');
				y -= h;
			}
			px(x, y, 'S');
		}
	},
	// Hilbert's hotel: a building whose floors go up out of sight, every window lit.
	cardinality: {
		kind: 'meadow',
		draw({ W, rect, px }) {
			const x = Math.floor(W / 2) - 9;
			rect(x, 0, 18, 32, 'R');
			for (let y = 1; y < 30; y += 3) for (let i = 0; i < 5; i++) px(x + 2 + i * 3, y, y % 2 ? 'Y' : 'y');
			rect(x + 7, 27, 4, 5, 'k');
		}
	},
	// Crates: a row of three, a row of four, and the three-by-four stack.
	'cardinal-arithmetic': {
		kind: 'meadow',
		draw({ W, spr }) {
			const crate = ['tttt', 'tWWt', 'tWWt', 'tttt'];
			const x = Math.floor(W / 2) - 8;
			for (let r = 0; r < 3; r++) for (let c = 0; c < 4; c++) spr(x + c * 4, 31 - r * 4, crate);
			for (let c = 0; c < 3; c++) spr(Math.floor(W * 0.1) + c * 5, 31, crate);
			for (let c = 0; c < 4; c++) spr(Math.floor(W * 0.68) + c * 5, 31, crate);
		}
	},
	// Two dice and a coin.
	probability: {
		kind: 'meadow',
		draw({ W, spr }) {
			const x = Math.floor(W / 2) - 12;
			spr(x, 30, ['LLLLLLL', 'LkLLLkL', 'LLLLLLL', 'LLLkLLL', 'LLLLLLL', 'LkLLLkL', 'LLLLLLL', 'lllllll']);
			spr(x + 10, 31, ['LLLLLLL', 'LkLLLLL', 'LLLLLLL', 'LLLkLLL', 'LLLLLLL', 'LLLLLkL', 'LLLLLLL', 'lllllll']);
			spr(x + 21, 30, ['.yyy.', 'yyoyy', '.yyy.']);
		}
	},
	// A trellis (a lattice) with a vine and grapes.
	orders: {
		kind: 'meadow',
		draw({ W, px, rect }) {
			const x0 = Math.floor(W * 0.2);
			const x1 = Math.floor(W * 0.78);
			for (let y = 12; y < 31; y++)
				for (let x = x0; x <= x1; x++) if ((x + y) % 6 === 0 || (x - y + 600) % 6 === 0) px(x, y, 'T');
			rect(x0 - 1, 11, 2, 21, 'w');
			rect(x1, 11, 2, 21, 'w');
			for (let i = 0; i < 9; i++) {
				const x = x0 + 3 + i * Math.floor((x1 - x0) / 9);
				px(x, 14 + (i % 3) * 5, 'G');
				px(x + 1, 15 + (i % 3) * 5, 'G');
				if (i % 2) for (const [a, b] of [[0, 2], [1, 2], [0, 3]]) px(x + a, 14 + (i % 3) * 5 + b, 'p');
			}
		}
	},
	// The gym: a training ground with a dummy, a rack of weights and a target.
	gym: {
		kind: 'mountains',
		draw({ W, spr, rect }) {
			const x = Math.floor(W / 2);
			spr(x - 26, 31, ['..TTT..', '.TTTTT.', '..TTT..', 'wwTTTww', '..TTT..', '..TTT..', '...W...', '...W...', '...W...', '..WWW..']);
			rect(x - 8, 22, 16, 1, 'W');
			for (const dx of [-8, 7]) rect(x + dx, 22, 1, 10, 'W');
			for (const dx of [-6, -1, 4]) rect(x + dx, 23, 2, 4, 'S');
			spr(x + 16, 31, ['..rrrrr..', '.rLLLLLr.', 'rLrrrrrLr', 'rLrLLLrLr', 'rLrLrLrLr', 'rLrLLLrLr', 'rLrrrrrLr', '.rLLLLLr.', '..rrrrr..', '....W....', '...W.W...']);
		}
	},
	// A tree that branches in two, again and again.
	'inductive-sets': {
		kind: 'meadow',
		draw({ W, g, line, rect }) {
			const grow = (x, y, len, ang, depth) => {
				const x2 = x + Math.round(Math.cos(ang) * len);
				const y2 = y - Math.round(Math.sin(ang) * len);
				line(x, y, x2, y2, depth > 2 ? 'W' : 'w');
				if (depth === 0) rect(x2 - 1, y2 - 1, 3, 2, 'G');
				else {
					grow(x2, y2, Math.max(2, Math.round(len * 0.7)), ang + 0.55, depth - 1);
					grow(x2, y2, Math.max(2, Math.round(len * 0.7)), ang - 0.55, depth - 1);
				}
			};
			const x = Math.floor(W / 2);
			grow(x, g(x) + 1, 7, Math.PI / 2, 4);
		}
	}
};
