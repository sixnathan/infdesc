// A small layered (Sugiyama-style) DAG layout for the world map: longest-path layers, dummy nodes
// for edges that span several layers, barycentre ordering sweeps, then x positions pulled towards
// neighbours. Coordinates are abstract: `rank` (layer) and `pos` (place within the layer, in units
// of node spacing); the caller maps them onto the screen in either orientation.
//
//   layout(nodes: string[], edges: {from, to}[]) ->
//     { nodes: Map id -> { rank, pos }, edges: [{ from, to, points: [{rank, pos}] }], ranks, width }

export function layout(ids, edges) {
	const succ = new Map(ids.map((id) => [id, []]));
	const pred = new Map(ids.map((id) => [id, []]));
	for (const e of edges) {
		if (!succ.has(e.from) || !succ.has(e.to)) continue;
		succ.get(e.from).push(e.to);
		pred.get(e.to).push(e.from);
	}
	// Longest path from the roots (ignoring any edge that would close a cycle).
	const rank = new Map();
	const visiting = new Set();
	const rankOf = (id) => {
		if (rank.has(id)) return rank.get(id);
		if (visiting.has(id)) return 0;
		visiting.add(id);
		let r = 0;
		for (const p of pred.get(id)) r = Math.max(r, rankOf(p) + 1);
		visiting.delete(id);
		rank.set(id, r);
		return r;
	};
	ids.forEach(rankOf);

	// Layers, with a dummy node per intermediate layer of a long edge.
	const layers = [];
	const put = (id, r) => (layers[r] ??= []).push(id);
	ids.forEach((id) => put(id, rank.get(id)));
	const chains = [];
	const nbrUp = new Map();
	const nbrDown = new Map();
	const link = (a, b) => {
		(nbrDown.get(a) ?? nbrDown.set(a, []).get(a)).push(b);
		(nbrUp.get(b) ?? nbrUp.set(b, []).get(b)).push(a);
	};
	let dummy = 0;
	for (const e of edges) {
		if (!rank.has(e.from) || !rank.has(e.to)) continue;
		const r0 = rank.get(e.from);
		const r1 = rank.get(e.to);
		if (r1 <= r0) {
			chains.push({ ...e, via: [] });
			continue;
		}
		const via = [];
		let prev = e.from;
		for (let r = r0 + 1; r < r1; r++) {
			const d = `\u0000d${dummy++}`;
			rank.set(d, r);
			put(d, r);
			via.push(d);
			link(prev, d);
			prev = d;
		}
		link(prev, e.to);
		chains.push({ ...e, via });
	}

	// Ordering: barycentre sweeps down and up; keep the best (fewest crossings) seen.
	const index = new Map();
	const reindex = () => layers.forEach((l) => l.forEach((id, i) => index.set(id, i)));
	reindex();
	const crossings = () => {
		let n = 0;
		for (let r = 0; r + 1 < layers.length; r++) {
			const es = [];
			for (const a of layers[r]) for (const b of nbrDown.get(a) ?? []) es.push([index.get(a), index.get(b)]);
			for (let i = 0; i < es.length; i++) for (let j = i + 1; j < es.length; j++) if ((es[i][0] - es[j][0]) * (es[i][1] - es[j][1]) < 0) n++;
		}
		return n;
	};
	let best = layers.map((l) => [...l]);
	let bestN = crossings();
	const sweep = (down) => {
		const order = down ? layers.map((_, i) => i).slice(1) : layers.map((_, i) => i).slice(0, -1).reverse();
		for (const r of order) {
			const nb = down ? nbrUp : nbrDown;
			const bc = new Map(
				layers[r].map((id) => {
					const ns = nb.get(id) ?? [];
					return [id, ns.length ? ns.reduce((s, x) => s + index.get(x), 0) / ns.length : index.get(id)];
				})
			);
			layers[r].sort((a, b) => bc.get(a) - bc.get(b) || index.get(a) - index.get(b));
			layers[r].forEach((id, i) => index.set(id, i));
		}
	};
	for (let it = 0; it < 12 && bestN > 0; it++) {
		sweep(it % 2 === 0);
		const n = crossings();
		if (n < bestN) {
			bestN = n;
			best = layers.map((l) => [...l]);
		}
	}
	layers.splice(0, layers.length, ...best);
	reindex();

	// Positions: start packed and centred, then pull each node towards the mean of its neighbours
	// while keeping order and a minimum gap (dummies need less room than worlds).
	const gap = (a, b) => (isDummy(a) && isDummy(b) ? 0.35 : isDummy(a) || isDummy(b) ? 0.6 : 1);
	const pos = new Map();
	const widest = Math.max(...layers.map((l) => l.length));
	for (const l of layers) l.forEach((id, i) => pos.set(id, i - (l.length - 1) / 2));
	for (let it = 0; it < 24; it++) {
		const down = it % 2 === 0;
		const rs = layers.map((_, i) => i);
		if (!down) rs.reverse();
		for (const r of rs) {
			const l = layers[r];
			const want = l.map((id) => {
				const ns = [...(nbrUp.get(id) ?? []), ...(nbrDown.get(id) ?? [])];
				return ns.length ? ns.reduce((s, x) => s + pos.get(x), 0) / ns.length : pos.get(id);
			});
			// Place left to right at the wanted spot or just right of the previous node, then shift
			// the whole layer back so its mean offset from the wanted spots is zero.
			const placed = [];
			for (let i = 0; i < l.length; i++) placed[i] = i ? Math.max(want[i], placed[i - 1] + gap(l[i - 1], l[i])) : want[i];
			const shift = placed.reduce((s, x, i) => s + (want[i] - x), 0) / l.length;
			for (let i = 0; i < l.length; i++) {
				let x = placed[i] + shift;
				if (i) x = Math.max(x, pos.get(l[i - 1]) + gap(l[i - 1], l[i]));
				pos.set(l[i], x);
			}
		}
	}
	const all = [...pos.values()];
	const min = Math.min(...all);
	const max = Math.max(...all);
	for (const [id, x] of pos) pos.set(id, x - (min + max) / 2);

	const nodes = new Map(ids.map((id) => [id, { rank: rank.get(id), pos: pos.get(id) }]));
	const outEdges = chains.map((c) => ({
		...c,
		points: [c.from, ...c.via, c.to].map((id) => ({ rank: rank.get(id), pos: pos.get(id) }))
	}));
	return { nodes, edges: outEdges, ranks: layers.length, width: Math.max(widest - 1, max - min) };
}

const isDummy = (id) => id.startsWith('\u0000');
