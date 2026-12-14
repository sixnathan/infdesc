// Gym: practice problems (gym sets, content/9x-gym-*). Every tactic of the story is unlocked there.
// The page lists the sets with their problems; filters by course and difficulty, and a button that
// opens a random unsolved problem among those shown.
import { h, icon, clear } from '../dom.js';
import { t } from '../i18n.js';
import { game, isSolved } from '../game.js';
import { href, go } from '../router.js';
import { renderMarkdown } from '../markdown.js';

const filters = { course: null, difficulty: null, unsolved: false };

const stars = (n) => (n ? '★'.repeat(n) + '☆'.repeat(Math.max(0, 3 - n)) : '');

export function renderGym(main, focusSet, { setCrumbs }) {
	setCrumbs(focusSet && game.worldById.get(focusSet) ? [{ label: t('gym.title'), href: href.gym() }, { label: game.worldById.get(focusSet).title }] : [{ label: t('gym.title') }]);
	const courses = [...new Set(game.gym.flatMap((w) => w.courses))].sort();

	const matches = (l) =>
		(!filters.course || l.worldObj.courses.includes(filters.course)) &&
		(!filters.difficulty || l.difficulty === filters.difficulty) &&
		(!filters.unsolved || !isSolved(l.id));

	function chip(label, active, onClick) {
		return h(`button.gym-chip${active ? '.is-active' : ''}`, { type: 'button', 'aria-pressed': String(active), on: { click: onClick } }, label);
	}

	function render() {
		const sets = game.gym.filter((w) => !focusSet || w.id === focusSet);
		const shown = sets.flatMap((w) => w.levels.filter(matches));
		const all = game.gym.flatMap((w) => w.levels);
		clear(
			main,
			h(
				'article.gym',
				h(
					'header.gym-head',
					h('h1', t('gym.title')),
					h('p.gym-lede', t('gym.intro')),
					h('p.muted.small', t('gym.solved', { solved: all.filter((l) => isSolved(l.id)).length, total: all.length }))
				),
				h(
					'div.gym-filters',
					courses.length
						? h('div.gym-filter', h('span.gym-filter-label', t('gym.course')), chip(t('gym.all'), !filters.course, () => ((filters.course = null), render())), courses.map((c) => chip(c, filters.course === c, () => ((filters.course = c), render()))))
						: null,
					h(
						'div.gym-filter',
						h('span.gym-filter-label', t('gym.level')),
						chip(t('gym.all'), !filters.difficulty, () => ((filters.difficulty = null), render())),
						[1, 2, 3].map((d) => chip(stars(d), filters.difficulty === d, () => ((filters.difficulty = d), render())))
					),
					h(
						'div.gym-filter',
						chip(t('gym.unsolvedOnly'), filters.unsolved, () => ((filters.unsolved = !filters.unsolved), render())),
						h(
							'button.btn.primary.btn-sm',
							{
								type: 'button',
								disabled: !shown.some((l) => !isSolved(l.id)),
								on: {
									click: () => {
										const open = shown.filter((l) => !isSolved(l.id));
										if (open.length) go(href.level(open[Math.floor(Math.random() * open.length)].id));
									}
								}
							},
							icon('play', 14),
							t('gym.random')
						)
					)
				),
				!shown.length
					? h('p.muted', t('gym.empty'))
					: sets.map((w) => {
							const ls = w.levels.filter(matches);
							if (!ls.length) return null;
							return h(
								'section.gym-set',
								h('h2', w.title, w.courses.length ? h('span.gym-courses', w.courses.join(' · ')) : null),
								w.intro ? h('div.gym-set-intro', renderMarkdown(w.intro)) : null,
								h(
									'ol.gym-list',
									ls.map((l) =>
										h(
											`li.gym-item${isSolved(l.id) ? '.is-solved' : ''}`,
											h(
												'a',
												{ href: href.level(l.id) },
												h('span.gym-check', isSolved(l.id) ? icon('check', 14) : null),
												h('span.gym-title', l.title),
												l.tags.length ? h('span.gym-tags', l.tags.join(' · ')) : null,
												h('span.gym-stars', { title: t('gym.difficulty') }, stars(l.difficulty))
											)
										)
									)
								)
							);
						})
			)
		);
	}
	render();
	return { refresh: render };
}
