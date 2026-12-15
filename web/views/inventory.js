// Inventory panel: Tactics | Theorems | Definitions known in the current level. Theorems have
// sub-tabs per category (the doc's `category`, else the namespace, else the world introducing it).
// Tiles show their state: new in this level (gold), available, disabled in this level (red),
// locked (grey; hidden unless "show locked items" is on). Clicking a tile opens its documentation.
// Under relaxed rules a locked item can be unlocked by hand.
import { h, icon, clear } from '../dom.js';
import { t } from '../i18n.js';
import { game, inventoryStates, isSolved } from '../game.js';
import { settings, unlockItem } from '../store.js';
import { href } from '../router.js';
import { renderMarkdown, highlightLean } from '../markdown.js';

const KINDS = ['tactics', 'theorems', 'definitions'];
const RANK = { new: 0, unlocked: 1, disabled: 2, locked: 3 };
const MATHLIB_DOCS = (name) => `https://leanprover-community.github.io/mathlib4_docs/find/?pattern=${encodeURIComponent(name)}#doc`;

export function categoryOf(item) {
	if (item.category) return item.category;
	if (item.provided) return item.levelObj?.worldObj.title ?? t('inv.other');
	const dot = item.name.lastIndexOf('.');
	if (dot > 0) return item.name.slice(0, dot);
	return item.levelObj?.worldObj.title ?? t('inv.other');
}

export function createInventory(root, { onToggle } = {}) {
	let level = null;
	let kind = 'tactics';
	let category = null; // theorem sub-tab; null = all
	let query = '';
	let open = null; // item whose docs are shown

	const tabs = h('div.inv-tabs', { role: 'tablist', 'aria-label': t('inv.title') });
	const subtabs = h('div.inv-subtabs', { role: 'tablist', 'aria-label': t('inv.categories') });
	const search = h('input.inv-search', { type: 'search', placeholder: t('inv.search'), 'aria-label': t('inv.search'), spellcheck: false, autocomplete: 'off' });
	const body = h('div.inv-body', { role: 'tabpanel' });
	const head = h(
		'div.panel-head',
		h('span.panel-head-gap'),
		h('button.icon.inv-search-btn', { type: 'button', title: t('inv.search'), 'aria-label': t('inv.search'), 'aria-expanded': 'false', on: { click: () => (tools.hidden ? openSearch() : closeSearch()) } }, icon('search', 16)),
		onToggle ? h('button.icon.collapse-btn', { type: 'button', title: t('panel.collapse'), 'aria-label': t('panel.collapse'), on: { click: onToggle } }, icon('right', 16)) : null
	);
	// Search stays out of the way until asked for (the header button, or the keyboard shortcut).
	const tools = h('div.inv-tools', { hidden: true }, h('label.inv-search-wrap', icon('search', 14), search));
	const searchBtn = head.querySelector('.inv-search-btn');
	function openSearch() {
		tools.hidden = false;
		searchBtn.setAttribute('aria-expanded', 'true');
		search.focus();
		search.select();
	}
	function closeSearch() {
		tools.hidden = true;
		searchBtn.setAttribute('aria-expanded', 'false');
		if (query) {
			search.value = '';
			query = '';
			render();
		}
		searchBtn.focus();
	}
	clear(root, head, tools, tabs, subtabs, body);

	search.addEventListener('input', () => {
		query = search.value.trim().toLowerCase();
		open = null;
		render();
	});
	search.addEventListener('keydown', (e) => {
		if (e.key === 'Escape') closeSearch();
		if (e.key === 'ArrowDown') body.querySelector('.inv-item')?.focus();
	});

	// Items of a kind with their state, minus those not shown (locked unless asked for; theorems
	// proven in the game until their level is solved), sorted available > disabled > locked.
	function itemsOf(k, states) {
		return [...game.inventory[k].values()]
			.map((item) => ({ item, state: states[k].get(item.name) ?? 'locked' }))
			.filter(({ item, state }) => (item.provided ? isSolved(item.level) || state === 'new' : true) && (state !== 'locked' || settings.showLocked || matches(item)))
			.filter(({ item }) => !query || matches(item))
			.sort((a, b) => RANK[a.state] - RANK[b.state] || (a.item.levelObj?.order ?? 1e9) - (b.item.levelObj?.order ?? 1e9) || a.item.name.localeCompare(b.item.name));
	}
	const matches = (item) => !!query && (item.name.toLowerCase().includes(query) || item.summary.toLowerCase().includes(query));

	function render() {
		if (!level) return;
		const states = inventoryStates(level);
		const lists = Object.fromEntries(KINDS.map((k) => [k, itemsOf(k, states)]));
		clear(
			tabs,
			KINDS.map((k) => {
				const news = lists[k].filter((x) => x.state === 'new').length;
				return h(
					'button.inv-tab',
					{ type: 'button', role: 'tab', 'aria-selected': String(k === kind), tabindex: k === kind ? 0 : -1, on: { click: () => ((kind = k), (open = null), render()), keydown: tabKeys } },
					t(`inv.${k}`),
					query ? h('span.count', lists[k].length) : news ? h('span.badge', { title: t('inv.state.new') }, news) : null
				);
			})
		);
		if (open) {
			subtabs.hidden = true;
			return renderDoc(open, states[open.kind].get(open.name) ?? 'locked');
		}
		let items = lists[kind];
		// Theorem categories.
		subtabs.hidden = kind !== 'theorems' || query !== '';
		if (kind === 'theorems' && !query) {
			const cats = [...new Set(items.map(({ item }) => categoryOf(item)))];
			if (category && !cats.includes(category)) category = null;
			if (cats.length > 1) {
				clear(
					subtabs,
					[null, ...cats].map((c) =>
						h('button.inv-subtab', { type: 'button', role: 'tab', 'aria-selected': String(c === category), on: { click: () => ((category = c), render()) } }, c ?? t('inv.all'))
					)
				);
				if (category) items = items.filter(({ item }) => categoryOf(item) === category);
			} else subtabs.hidden = true;
		}
		if (!items.length) {
			clear(body, h('p.muted.inv-empty', query ? t('inv.noMatch', { q: query }) : t('inv.empty')));
			return;
		}
		clear(
			body,
			h(
				'ul.inv-grid',
				items.map(({ item, state }) =>
					h(
						'li',
						h(
							`button.inv-item.st-${state}`,
							{
								type: 'button',
								title: [item.summary, state === 'unlocked' ? '' : stateText(item, state)].filter(Boolean).join('\n'),
								dataset: { name: item.name },
								on: {
									click: () => {
										open = item;
										render();
										body.querySelector('.inv-doc-back')?.focus();
									},
									keydown: listKeys
								}
							},
							state === 'locked' ? icon('lock', 12, 'inv-lock') : null,
							h('code.inv-name', item.name),
							item.provided && isSolved(item.level) ? h('span.tag.tag-proven', t('inv.proven')) : null
						)
					)
				)
			)
		);
	}

	function stateText(item, state) {
		if (state === 'disabled') return t('inv.disabled');
		if (state === 'locked') {
			const l = item.levelObj;
			if (!l) return t('inv.locked');
			return t(item.provided ? 'inv.lockedProvides' : 'inv.lockedWhere', { world: l.worldObj.title, n: l.index });
		}
		return t(`inv.state.${state}`);
	}

	function renderDoc(item, state) {
		const l = item.levelObj;
		const levelLink = l ? h('a', { href: href.level(l.id) }, `${l.worldObj.title}, ${t('level.n', { n: l.index })}: ${l.title}`) : null;
		const facts = [];
		if (item.provided && l) facts.push(h('li', h('span.fact-label', t('inv.provenIn')), levelLink));
		else if (l) facts.push(h('li', h('span.fact-label', t('inv.introducedIn')), levelLink));
		if (!item.provided && item.kind !== 'tactics') facts.push(h('li', h('a', { href: MATHLIB_DOCS(item.name), target: '_blank', rel: 'noopener' }, t('inv.mathlibDocs'), icon('arrowRight', 12))));
		clear(
			body,
			h(
				'article.inv-doc',
				h(
					'div.inv-doc-head',
					h('button.icon.inv-doc-back', { type: 'button', 'aria-label': t('inv.back'), title: t('inv.back'), on: { click: () => ((open = null), render()) } }, icon('left')),
					h('code.inv-doc-name', item.name),
					state === 'unlocked' ? null : h(`span.tag.st-tag-${state}`, t(`inv.state.${state}`))
				),
				state === 'disabled' ? h('p.notice.notice-warn', icon('alert', 14), t('inv.disabled')) : null,
				state === 'locked' ? h('p.notice', icon('lock', 14), stateText(item, state)) : null,
				state === 'locked' && settings.rules === 'relaxed'
					? h('button.btn.btn-sm.unlock-btn', { type: 'button', on: { click: () => (unlockItem(item.kind, item.name), render()) } }, icon('lock', 14), t('inv.unlock'))
					: null,
				item.statement ? h('pre.code.inv-statement', h('code', highlightLean(item.statement))) : null,
				item.doc ? renderMarkdown(item.doc, { headingOffset: 2 }) : h('p.muted', item.summary || t('inv.noDoc')),
				facts.length ? h('ul.inv-facts', facts) : null
			)
		);
	}

	function tabKeys(e) {
		if (e.key !== 'ArrowRight' && e.key !== 'ArrowLeft') return;
		const i = KINDS.indexOf(kind);
		kind = KINDS[(i + (e.key === 'ArrowRight' ? 1 : KINDS.length - 1)) % KINDS.length];
		open = null;
		render();
		tabs.querySelector('[aria-selected=true]')?.focus();
	}
	function listKeys(e) {
		const all = [...body.querySelectorAll('.inv-item')];
		const i = all.indexOf(e.currentTarget);
		const cols = Math.max(1, Math.round(body.querySelector('.inv-grid').offsetWidth / (e.currentTarget.offsetWidth || 1)));
		const step = { ArrowRight: 1, ArrowLeft: -1, ArrowDown: cols, ArrowUp: -cols }[e.key];
		if (!step) return;
		e.preventDefault();
		(all[i + step] ?? (step < 0 && !tools.hidden ? search : null))?.focus();
	}

	return {
		setLevel(l) {
			level = l;
			open = null;
			// Default theorem sub-tab: the level's `theorem_tab`, else the category of a new theorem.
			const states = inventoryStates(l);
			const fresh = [...game.inventory.theorems.values()].find((x) => states.theorems.get(x.name) === 'new');
			category = l.theoremTab ?? (fresh ? categoryOf(fresh) : null);
			render();
		},
		refresh: render,
		focusSearch: openSearch,
		/** Opens the docs of an item by name (from a link in text). */
		show(kindName, name) {
			const item = game.inventory[kindName]?.get(name);
			if (!item) return;
			kind = kindName;
			open = item;
			render();
		}
	};
}
