// Definitions in level text. A word that names a definition the player has met (its terms: the words
// its defining paragraph puts in italics, see tools/extract.mjs) is marked where it first appears in
// a text. Pointing at it or focusing it shows the definition in a card beside the word; clicking it
// (on a touch screen: tapping it again) opens the definition in Tools.
//
//   const glossary = createGlossary({ open: (item) => … });
//   glossary.mark(rootElement, definitions);   // after rendering markdown into rootElement
//   glossary.hide(); glossary.destroy();
import { h, clear } from './dom.js';
import { renderMarkdown } from './markdown.js';
import { t } from './i18n.js';

// Text inside these is never marked: code and maths are not prose, links and buttons already act.
const SKIP = 'code, pre, .math, a, button, h1, h2, h3, .term, .term-card';
const SHOW_MS = 120; // pointing at a word: wait this long, so that passing over it shows nothing
const HIDE_MS = 220; // leaving it: time to move into the card

export function createGlossary({ open }) {
	const card = h('div.term-card', { id: 'term-card', role: 'tooltip', hidden: true });
	document.body.append(card);
	let current = null; // the marked word whose card is shown
	let timer = 0;

	function show(term) {
		clearTimeout(timer);
		if (current === term && !card.hidden) return;
		current?.removeAttribute('aria-describedby');
		current = term;
		clear(card, renderMarkdown(term.item.definition), h('p.term-card-more', t('glossary.more')));
		card.hidden = false;
		term.setAttribute('aria-describedby', card.id);
		place(term);
	}
	function hide() {
		clearTimeout(timer);
		card.hidden = true;
		current?.removeAttribute('aria-describedby');
		current = null;
	}
	const later = (fn, ms) => {
		clearTimeout(timer);
		timer = setTimeout(fn, ms);
	};

	// Below the line the word is on, or above it when there is no room; never off the screen.
	function place(term) {
		const rects = [...term.getClientRects()];
		const r = rects[0] ?? term.getBoundingClientRect();
		const margin = 8;
		const { width, height } = card.getBoundingClientRect();
		const below = r.bottom + 6;
		const top = below + height > innerHeight - margin && r.top - 6 - height > margin ? r.top - 6 - height : below;
		const left = Math.min(Math.max(r.left, margin), innerWidth - width - margin);
		card.style.translate = `${Math.round(left)}px ${Math.round(top)}px`;
	}

	function activate(term) {
		hide();
		open(term.item);
	}
	function onPointerEnter(e) {
		if (e.pointerType !== 'mouse') return;
		const term = e.currentTarget;
		card.hidden ? later(() => show(term), SHOW_MS) : show(term);
	}
	function onPointerLeave(e) {
		if (e.pointerType === 'mouse') later(hide, HIDE_MS);
	}
	// A touch has no hover: the first tap shows the card, the second opens the definition. Whether
	// the card was already up is read when the finger comes down, before the tap focuses the word.
	let shownAtTouch = false;
	function onPointerDown(e) {
		shownAtTouch = !card.hidden && current === e.currentTarget;
	}
	function onClick(e) {
		const term = e.currentTarget;
		if (e.pointerType && e.pointerType !== 'mouse' && !shownAtTouch) return show(term);
		activate(term);
	}
	function onKey(e) {
		const term = e.currentTarget;
		if (e.key === 'Enter' || e.key === ' ') {
			e.preventDefault();
			activate(term);
		} else if (e.key === 'Escape' && !card.hidden) {
			e.stopPropagation();
			hide();
		}
	}

	card.addEventListener('pointerenter', () => clearTimeout(timer));
	card.addEventListener('pointerleave', (e) => e.pointerType === 'mouse' && later(hide, HIDE_MS));
	const onScroll = (e) => !card.contains(e.target) && hide();
	const onPointerDownOutside = (e) => !card.contains(e.target) && !e.target.closest?.('.term') && hide();
	addEventListener('scroll', onScroll, true);
	addEventListener('pointerdown', onPointerDownOutside);

	function makeTerm(text, item) {
		return h(
			'span.term',
			{
				tabindex: 0,
				role: 'button',
				on: { pointerenter: onPointerEnter, pointerleave: onPointerLeave, pointerdown: onPointerDown, click: onClick, keydown: onKey, focus: (e) => show(e.currentTarget), blur: () => later(hide, 0) }
			},
			text
		);
	}

	return {
		/** Marks, in `root`, the first appearance of each of `items` (definitions with terms). */
		mark(root, items) {
			const byTerm = new Map();
			for (const item of items) for (const term of item.terms ?? []) if (item.definition) byTerm.set(term, item);
			if (!byTerm.size) return;
			const words = [...byTerm.keys()].sort((a, b) => b.length - a.length).map(escape).map((w) => w.replace(/ /g, '\\s+'));
			// Whole words, any case, plurals included: "subset", "Subsets", "power sets".
			const pattern = new RegExp(`(?<![\\p{L}\\p{N}])(${words.join('|')})(?:s|es)?(?![\\p{L}\\p{N}])`, 'giu');
			const done = new Set();
			const walker = document.createTreeWalker(root, NodeFilter.SHOW_TEXT, {
				acceptNode: (n) => (n.parentElement?.closest(SKIP) ? NodeFilter.FILTER_REJECT : NodeFilter.FILTER_ACCEPT)
			});
			const nodes = [];
			while (walker.nextNode()) nodes.push(walker.currentNode);
			for (const node of nodes) {
				const parts = [];
				let last = 0;
				for (const m of node.data.matchAll(pattern)) {
					const item = byTerm.get(m[1].toLowerCase().replace(/\s+/g, ' '));
					if (!item || done.has(item)) continue;
					done.add(item);
					const span = makeTerm(m[0], item);
					span.item = item;
					parts.push(node.data.slice(last, m.index), span);
					last = m.index + m[0].length;
				}
				if (parts.length) node.replaceWith(...parts, node.data.slice(last));
			}
		},
		hide,
		/** Whether a card is shown for a word inside `el`. */
		shownFrom: (el) => !card.hidden && !!current && el.contains(current),
		destroy() {
			hide();
			removeEventListener('scroll', onScroll, true);
			removeEventListener('pointerdown', onPointerDownOutside);
			card.remove();
		}
	};
}

const escape = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
