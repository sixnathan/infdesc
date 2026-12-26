// Gym: practice problems (gym sets, content/9*-gym-*). Every tactic of the story is unlocked there.
// Problems are blind until solved (see ../gym.js): the main way in is a random draw, and the lists
// show statements instead of titles. Filters apply to the draw and to the lists.
import { h, s, icon, clear } from '../dom.js';
import { worldBanner } from '../banner.js';
import { WORLD_ICONS } from '../world-icons.js';
import { t } from '../i18n.js';
import { game, isSolved } from '../game.js';
import { settings, setSetting } from '../store.js';
import { href, go } from '../router.js';
import { renderMarkdown } from '../markdown.js';
import { TOPICS, topicsOf } from '../topics.js';
import { run, saveRun, matches, canDraw, startRun, stopRun, isMasked, shownTitle, shownDescription, missing, isReady } from '../gym.js';

const GROUPS = ['variations', 'exams', 'topics', 'book', 'drills'];
const solvedIn = (ls) => ls.filter((l) => isSolved(l.id)).length;
// A pixel progress bar: what is solved, out of what there is.
const bar = (done, total) => h('span.gym-bar', { role: 'img', 'aria-label': t('gym.solved', { solved: done, total }) }, h('span', { style: { width: `${total ? (100 * done) / total : 0}%` } }));
// A topic's picture: its own, else that of the first world that teaches it.
const PICTURE_OF = { logic: 'propositional', countability: 'countable', divisibility: 'division', sequences: 'convergence' };
function picture(topic, size = 30) {
	const art = WORLD_ICONS[topic.id] ?? WORLD_ICONS[PICTURE_OF[topic.id]] ?? WORLD_ICONS[topic.worlds[0]];
	const svg = s('svg.gym-pic', { viewBox: '0 0 10 10', width: size, height: size, 'shape-rendering': 'crispEdges', 'aria-hidden': 'true' });
	for (const part of art ?? []) svg.append(s('path', { d: part.d, fill: part.fill }));
	return svg;
}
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

	// How many unsolved problems of a topic can be opened now, or, if none, the first world to finish.
	function readyLine(ls) {
		const open = ls.filter((l) => !isSolved(l.id));
		if (!open.length || settings.gymAnyOrder) return null;
		const ready = open.filter(isReady).length;
		if (ready) return h('span.gym-topic-ready', t('gym.ready', { n: ready }));
		// The problem that opens soonest: the one whose furthest missing level comes earliest in the story.
		let first = null;
		for (const l of open) {
			const far = missing(l).reduce((m, x) => (!m || x.last.order > m.last.order ? x : m), null);
			if (far && (!first || far.last.order < first.last.order)) first = far;
		}
		first = first?.world;
		return h('span.gym-topic-ready.is-locked', icon('lock', 11), first ? t('gym.after', { world: first.title }) : t('gym.locked'));
	}

	function itemEl(l) {
		const masked = isMasked(l);
		const ready = isReady(l);
		return h(
			`li.gym-item${isSolved(l.id) ? '.is-solved' : ''}${masked ? '.is-masked' : ''}${ready ? '' : '.is-locked'}`,
			h(
				'a',
				{ href: href.level(l.id), 'aria-label': shownTitle(l), on: { click: stopRun } },
				h('span.gym-check', isSolved(l.id) ? icon('check', 14) : ready ? null : icon('lock', 13)),
				masked && l.description ? h('span.gym-statement', renderMarkdown(shownDescription(l))) : h('span.gym-title', shownTitle(l)),
				!masked && l.tags.length && !l.family ? h('span.gym-tags', l.tags.join(' · ')) : null,
				ready ? null : h('span.gym-needs', t('gym.needs', { worlds: missing(l).map((m) => m.world.title).join(', ') })),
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
				'summary.slot',
				h('span.gym-set-title', w.title.replace(/^Variations: /, '')),
				h('span.gym-count', shown === w.levels.length ? `${solvedIn(w.levels)} / ${w.levels.length}` : t('gym.shown', { n: shown })),
				bar(solvedIn(w.levels), w.levels.length)
			),
			body
		);
	}

	// Like a puzzle site's "train weak themes": the topic with the smallest share solved, among those
	// with something left to solve under the other filters.
	function weakest(pickable) {
		if (focus) return null;
		let best = null;
		for (const x of TOPICS) {
			const ls = pickable.filter((l) => topicsOf(l.tags).includes(x));
			const left = ls.length - solvedIn(ls);
			if (!left) continue;
			const share = solvedIn(ls) / ls.length;
			if (!best || share < best.share || (share === best.share && left > best.left)) best = { x, share, left };
		}
		if (!best) return null;
		return h(
			'button.btn.gym-weakest',
			{
				type: 'button',
				on: {
					click: () => {
						run.topics = [best.x.id];
						saveRun();
						const l = startRun(null);
						if (l) go(href.level(l.id));
					}
				}
			},
			picture(best.x, 20),
			t('gym.weakest', { topic: best.x.title })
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
				worldBanner('gym'),
				h('header.gym-head', h('h1', focus ? focus.title : t('gym.title'))),
				h(
					'div.gym-draw.slot',
					h(
						'div.gym-draw-actions',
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
					weakest(pickable.filter(isReady))
					),
					!canDraw() && pickable.some((l) => !isSolved(l.id)) ? h('p.muted.gym-none-ready', t('gym.noneReady')) : null,
					h('div.gym-draw-progress', h('span.gym-draw-count', h('b', String(solvedIn(chosen))), ` / ${chosen.length} `, h('span.gym-draw-unit', t('gym.solvedShort'))), bar(solvedIn(chosen), chosen.length))
				),
				h(
					'div.gym-filters',
					h(
						'div.gym-bar-row',
						focus ? null : h('div.seg-row', { role: 'group', 'aria-label': t('gym.course') }, chip(t('gym.all'), !run.course, set('course', null)), courses.map((c) => chip(c, run.course === c, set('course', c)))),
						h('div.seg-row', { role: 'group', 'aria-label': t('gym.level') }, chip(t('gym.all'), !run.difficulty, set('difficulty', null)), [1, 2, 3].map((d) => chip(h('span.gym-stars', stars(d)), run.difficulty === d, set('difficulty', d)))),
						h(
							'div.seg-row',
							{ role: 'group', 'aria-label': t('gym.show') },
							chip(t('gym.unsolvedOnly'), run.unsolved, set('unsolved', !run.unsolved)),
							chip(t('gym.titles'), settings.gymTitles, () => {
								setSetting('gymTitles', !settings.gymTitles);
								render();
							})
						)
					),
					h(
						'div.gym-topics',
						{ role: 'group', 'aria-label': t('gym.topics') },
						TOPICS.map((x) => {
							const inTopic = pickable.filter((l) => topicsOf(l.tags).includes(x));
							const on = run.topics.includes(x.id);
							if (!on && !all.some((l) => topicsOf(l.tags).includes(x))) return null;
							return h(
								`button.gym-topic${on ? '.is-active' : ''}`,
								{ type: 'button', disabled: !inTopic.length && !on, 'aria-pressed': String(on), on: { click: set('topics', on ? run.topics.filter((id) => id !== x.id) : [...run.topics, x.id]) } },
								picture(x),
								h('span.gym-topic-title', x.title),
								h('span.gym-topic-count', `${solvedIn(inTopic)}/${inTopic.length}`),
								bar(solvedIn(inTopic), inTopic.length),
								readyLine(inTopic)
							);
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
								return h('section.gym-group', h('h2', t(`gym.group.${g}`)), h('div.gym-sets', inGroup.map(setEl)));
							})
			)
		);
	}
	render();
	return { refresh: render };
}
