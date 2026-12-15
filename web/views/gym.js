// Gym: practice problems (gym sets, content/9*-gym-*). Every tactic of the story is unlocked there.
// Problems are blind until solved (see ../gym.js): the main way in is a random draw, and the lists
// show statements instead of titles. Filters apply to the draw and to the lists.
import { h, icon, clear } from '../dom.js';
import { t } from '../i18n.js';
import { game, isSolved } from '../game.js';
import { settings, setSetting } from '../store.js';
import { href, go } from '../router.js';
import { renderMarkdown } from '../markdown.js';
import { TOPICS, topicsOf } from '../topics.js';
import { run, saveRun, matches, canDraw, startRun, stopRun, isMasked, shownTitle, shownDescription } from '../gym.js';

const GROUPS = ['variations', 'exams', 'topics', 'book', 'drills'];
const stars = (n) => (n ? '★'.repeat(n) + '☆'.repeat(Math.max(0, 3 - n)) : '');

export function renderGym(main, focusId, { setCrumbs }) {
	const focus = game.gym.find((w) => w.id === focusId) ?? null;
	setCrumbs(focus ? [{ label: t('gym.title'), href: href.gym() }, { label: focus.title }] : [{ label: t('gym.title') }]);
	const courses = [...new Set(game.gym.flatMap((w) => w.courses))].sort();
	if (run.set !== (focus?.id ?? null)) {
		run.set = focus?.id ?? null;
		run.trail = [];
		saveRun();
	}

	const set = (field, value) => () => {
		run[field] = value;
		saveRun();
		// The page is drawn anew: keep the keyboard on the same chip.
		const at = [...main.querySelectorAll('.gym-chip')].indexOf(document.activeElement);
		render();
		main.querySelectorAll('.gym-chip')[at]?.focus();
	};
	const chip = (label, active, onClick, disabled = false) => h(`button.gym-chip${active ? '.is-active' : ''}`, { type: 'button', disabled, 'aria-pressed': String(active), on: { click: onClick } }, label);

	function itemEl(l) {
		const masked = isMasked(l);
		return h(
			`li.gym-item${isSolved(l.id) ? '.is-solved' : ''}${masked ? '.is-masked' : ''}`,
			h(
				'a',
				{ href: href.level(l.id), 'aria-label': shownTitle(l), on: { click: stopRun } },
				h('span.gym-check', isSolved(l.id) ? icon('check', 14) : null),
				masked && l.description ? h('span.gym-statement', renderMarkdown(shownDescription(l))) : h('span.gym-title', shownTitle(l)),
				!masked && l.tags.length && !l.family ? h('span.gym-tags', l.tags.join(' · ')) : null,
				h('span.gym-stars', { title: t('gym.difficulty') }, stars(l.difficulty))
			)
		);
	}

	function setBody(w) {
		const ls = w.levels.filter((l) => matches(l));
		const families = [...new Set(w.levels.map((l) => l.family))];
		return [
			w.intro ? h('div.gym-set-intro', renderMarkdown(w.intro)) : null,
			families.map((f, i) => {
				const mine = ls.filter((l) => l.family === f);
				if (!mine.length) return null;
				const named = f && w.levels.filter((l) => l.family === f).every((l) => !isMasked(l));
				return [f ? h('h3.gym-family', named ? f : t('gym.idea', { n: i + 1 })) : null, h('ol.gym-list', mine.map(itemEl))];
			})
		];
	}

	function setEl(w) {
		const shown = w.levels.filter((l) => matches(l)).length;
		const body = h('div.gym-set-body');
		const fill = () => body.childElementCount || clear(body, setBody(w));
		const isOpen = w === focus || run.open.includes(w.id);
		if (isOpen) fill();
		return h(
			'details.gym-set',
			{
				open: isOpen,
				on: {
					toggle: (e) => {
						run.open = run.open.filter((id) => id !== w.id);
						if (e.currentTarget.open) {
							fill();
							run.open.push(w.id);
						}
						saveRun();
					}
				}
			},
			h(
				'summary',
				icon('right', 16),
				h('span.gym-set-title', w.title),
				h('span.gym-courses', w.courses.join(' · ')),
				h('span.gym-count', shown === w.levels.length ? `${w.levels.filter((l) => isSolved(l.id)).length} / ${w.levels.length}` : t('gym.shown', { n: shown }))
			),
			body
		);
	}

	function render() {
		const sets = focus ? [focus] : game.gym;
		const all = sets.flatMap((w) => w.levels);
		const shown = all.filter((l) => matches(l));
		const chosen = all.filter((l) => matches(l, 'unsolved'));
		const pickable = all.filter((l) => matches(l, 'topics'));
		clear(
			main,
			h(
				'article.gym',
				h('header.gym-head', h('h1', focus ? focus.title : t('gym.title')), focus ? null : h('p.gym-lede', t('gym.intro'))),
				h(
					'div.gym-draw',
					h(
						'button.btn.primary.btn-lg',
						{
							type: 'button',
							disabled: !canDraw(),
							on: {
								click: () => {
									const l = startRun(focus?.id ?? null);
									if (l) go(href.level(l.id));
								}
							}
						},
						icon('shuffle', 18),
						t('gym.random')
					),
					h('span.muted', t('gym.solved', { solved: chosen.filter((l) => isSolved(l.id)).length, total: chosen.length }))
				),
				h(
					'div.gym-filters',
					h(
						'div.gym-filter',
						h('span.gym-filter-label', t('gym.topics')),
						h(
							'div.gym-topics',
							chip(t('gym.all'), !run.topics.length, set('topics', [])),
							TOPICS.map((x) => {
								const n = pickable.filter((l) => topicsOf(l.tags).includes(x)).length;
								const on = run.topics.includes(x.id);
								if (!on && !all.some((l) => topicsOf(l.tags).includes(x))) return null;
								return chip([x.title, h('span.gym-chip-count', n)], on, set('topics', on ? run.topics.filter((id) => id !== x.id) : [...run.topics, x.id]), !n && !on);
							})
						)
					),
					focus
						? null
						: h('div.gym-filter', h('span.gym-filter-label', t('gym.course')), chip(t('gym.all'), !run.course, set('course', null)), courses.map((c) => chip(c, run.course === c, set('course', c)))),
					h(
						'div.gym-filter',
						h('span.gym-filter-label', t('gym.level')),
						chip(t('gym.all'), !run.difficulty, set('difficulty', null)),
						[1, 2, 3].map((d) => chip(stars(d), run.difficulty === d, set('difficulty', d)))
					),
					h(
						'div.gym-filter',
						h('span.gym-filter-label', t('gym.show')),
						chip(t('gym.unsolvedOnly'), run.unsolved, set('unsolved', !run.unsolved)),
						chip(t('gym.titles'), settings.gymTitles, () => {
							setSetting('gymTitles', !settings.gymTitles);
							render();
						})
					)
				),
				!shown.length
					? h('p.muted', t('gym.empty'))
					: focus
						? setEl(focus)
						: GROUPS.map((g) => {
								const inGroup = sets.filter((w) => w.group === g && w.levels.some((l) => matches(l)));
								if (!inGroup.length) return null;
								return h('section.gym-group', h('h2', t(`gym.group.${g}`)), h('p.gym-group-note', t(`gym.groupNote.${g}`)), inGroup.map(setEl));
							})
			)
		);
	}
	render();
	return { refresh: render };
}
