// The header's one menu. It opens on hover (mouse) or click, and lists words, not icons. Pages add
// their own items in front: sections() returns [[{ label, href | run }, …], …].
import { h, clear } from './dom.js';
import { t } from './i18n.js';

export function createMenu(sections) {
	const list = h('div.menu-list', { hidden: true });
	const button = h('button.menu-btn', { type: 'button', 'aria-expanded': 'false', 'aria-haspopup': 'true' }, t('nav.menu'));
	const root = h('div.menu', button, list);
	let pinned = false; // opened by a click: stays until the next click, Escape or a choice
	let timer = 0;

	function open() {
		clearTimeout(timer);
		if (!list.hidden) return;
		clear(
			list,
			sections().filter((s) => s.length).map((s) =>
				h('ul', s.map((x) => h('li', x.href
					? h('a', { href: x.href, on: { click: close } }, x.label)
					: h('button', { type: 'button', on: { click: () => (close(), x.run()) } }, x.label))))
			)
		);
		list.hidden = false;
		button.setAttribute('aria-expanded', 'true');
	}
	function close() {
		clearTimeout(timer);
		pinned = false;
		list.hidden = true;
		button.setAttribute('aria-expanded', 'false');
	}

	button.addEventListener('click', () => {
		if (pinned) return close();
		open();
		pinned = true;
	});
	root.addEventListener('pointerenter', (e) => e.pointerType === 'mouse' && open());
	root.addEventListener('pointerleave', (e) => {
		if (e.pointerType === 'mouse' && !pinned) timer = setTimeout(close, 250);
	});
	root.addEventListener('keydown', (e) => {
		const items = [...list.querySelectorAll('a, button')];
		if (e.key === 'Escape' && !list.hidden) {
			e.stopPropagation();
			close();
			button.focus();
		} else if ((e.key === 'ArrowDown' || e.key === 'ArrowUp') && items.length) {
			e.preventDefault();
			const i = items.indexOf(document.activeElement);
			items[(i + (e.key === 'ArrowDown' ? 1 : items.length - (i < 0 ? 0 : 1))) % items.length].focus();
		}
	});
	document.addEventListener('pointerdown', (e) => !root.contains(e.target) && close());
	return root;
}
