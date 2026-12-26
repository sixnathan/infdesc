// The notebook: every level the player has rated or written notes on, with both, newest first or
// hardest first. The notes can be edited here too.
import { h, clear, debounce } from '../dom.js';
import { t } from '../i18n.js';
import { game } from '../game.js';
import { href } from '../router.js';
import { progress, setNotes } from '../store.js';
import { shownTitle } from '../gym.js';

let order = 'recent'; // recent | hardest

export function renderNotebook(main, { setCrumbs }) {
	setCrumbs([{ label: t('notes.title') }]);
	const render = () => {
		const rows = Object.entries(progress.levels)
			.filter(([id, p]) => game.levels.has(id) && (p.rating || p.notes?.trim()))
			.map(([id, p]) => ({ level: game.levels.get(id), p, at: Math.max(p.notesAt ?? 0, p.ratingAt ?? 0) }));
		rows.sort((a, b) => (order === 'hardest' ? (b.p.rating ?? 0) - (a.p.rating ?? 0) : 0) || b.at - a.at);
		const chip = (k) => h(`button.gym-chip${order === k ? '.is-active' : ''}`, { type: 'button', 'aria-pressed': String(order === k), on: { click: () => ((order = k), render()) } }, t(`notes.${k}`));
		clear(
			main,
			h(
				'article.lesson.notebook',
				h('h1', t('notes.title')),
				rows.length ? h('div.seg-row', { role: 'group' }, chip('recent'), chip('hardest')) : h('p.muted', t('notes.empty')),
				h(
					'ul.notebook-list',
					rows.map(({ level, p }) => {
						const w = game.worldById.get(level.world);
						const later = debounce((v) => setNotes(level.id, v), 400);
						const box = h('textarea.my-notes-text', { rows: Math.min(8, Math.max(2, (p.notes ?? '').split('\n').length + 1)), 'aria-label': t('notes.label'), placeholder: t('notes.placeholder'), on: { input: (e) => later(e.target.value), change: (e) => setNotes(level.id, e.target.value) } });
						box.value = p.notes ?? '';
						return h(
							'li.notebook-item',
							h('div.notebook-head', h('a', { href: href.level(level.id) }, shownTitle(level)), h('span.muted', w?.title ?? ''), p.rating ? h('span.rate-badge', { title: t('notes.difficulty') }, `${p.rating}/10`) : null),
							box
						);
					})
				)
			)
		);
	};
	render();
	return { refresh: () => document.activeElement?.matches?.('.notebook textarea') || render() };
}
