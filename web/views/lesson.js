// A world's lesson: its mathematics as a short reading (content/<world>/lesson.md), with the
// world's levels listed at the end.
import { h, icon, clear } from '../dom.js';
import { t } from '../i18n.js';
import { game, isSolved, nextUnsolved } from '../game.js';
import { href } from '../router.js';
import { worldTopics, practise } from '../gym.js';
import { renderMarkdown } from '../markdown.js';

export function renderLesson(main, id, { setCrumbs }) {
	const w = game.worldById.get(id);
	setCrumbs(w ? [{ label: t('map.title'), href: href.map() }, { label: w.title, href: href.world(w.id) }, { label: t('lesson.short') }] : [{ label: t('map.title'), href: href.map() }]);
	const render = () => {
		if (!w) return clear(main, h('section.notfound', h('p', t('lesson.none'))));
		const start = nextUnsolved(w) ?? w.levels[0];
		clear(
			main,
			h(
				'article.lesson',
				h('p.eyebrow', w.chapter ? t('world.follows', { section: w.chapter }) : t('lesson.short')),
				h('h1', w.title),
				w.lesson ? h('div.lesson-body', renderMarkdown(w.lesson, { headingOffset: 0 })) : h('p.muted', t('lesson.none')),
				start ? h('div.lesson-actions', h('a.btn.primary', { href: href.level(start.id) }, t('lesson.play'), icon('arrowRight', 16)), worldTopics(w).length ? h('a.btn', { href: href.gym(), on: { click: () => practise(w) } }, icon('gym', 16), t('gym.practise')) : null) : null,
				h(
					'ol.lesson-levels',
					w.levels.map((l) => h(`li${isSolved(l.id) ? '.is-solved' : ''}`, h('a', { href: href.level(l.id) }, l.title), isSolved(l.id) ? icon('check', 14) : null))
				)
			)
		);
	};
	render();
	return { refresh: render };
}
