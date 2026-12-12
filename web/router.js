// Hash routes, so static hosting needs no fallback:
//   #/                 landing page
//   #/map              world map
//   #/world/<id>       world map with that world open
//   #/level/<id>       a level
//   #/notes            the player's notes, all levels
export function parseRoute(hash = location.hash) {
	const path = decodeURIComponent(hash.replace(/^#\/?/, '')).replace(/\/+$/, '');
	const [head, ...rest] = path.split('/');
	const id = rest.join('/');
	if (!head) return { name: 'home' };
	if (head === 'map') return { name: 'map' };
	if (head === 'notes') return { name: 'notes' };
	if (head === 'world' && id) return { name: 'world', id };
	if (head === 'level' && id) return { name: 'level', id };
	return { name: 'notfound', path };
}

export const href = {
	home: () => '#/',
	map: () => '#/map',
	notes: () => '#/notes',
	world: (id) => `#/world/${encodeURIComponent(id)}`,
	level: (id) => `#/level/${encodeURIComponent(id)}`
};

export function go(hash, { replace = false } = {}) {
	if (location.hash === hash) return;
	if (replace) {
		history.replaceState(null, '', hash);
		dispatchEvent(new HashChangeEvent('hashchange'));
	} else location.hash = hash;
}

export function onRoute(fn) {
	addEventListener('hashchange', () => fn(parseRoute()));
	fn(parseRoute());
}
