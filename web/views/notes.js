// Notebook: the player's notes from every level, in game order, each under its level's title.
import { h, icon, clear } from '../dom.js';
import { t } from '../i18n.js';
import { game } from '../game.js';
import { progress } from '../store.js';
import { href } from '../router.js';

export function renderNotes(main, { setCrumbs }) {
	setCrumbs([{ label: t('notes.title') }]);
	const render = () => {
		const worlds = [...game.worlds, ...game.gym]
			.map((w) => ({ w, levels: w.levels.filter((l) => progress.levels[l.id]?.notes?.trim()) }))
			.filter((x) => x.levels.length);
		clear(
			main,
			h(
				'article.notebook',
				h('h1', t('notes.title')),
				!worlds.length
					? h('p.muted', t('notes.empty'))
					: worlds.map(({ w, levels }) =>
							h(
								'section.notebook-world',
								h('h2', h('span.notebook-chapter', w.chapter ?? ''), w.title),
								levels.map((l) =>
									h(
										'div.notebook-entry',
										h('a.notebook-level', { href: href.level(l.id) }, h('span.notebook-index', `${l.index}.`), l.title, icon('right', 14)),
										h('p.notebook-text', progress.levels[l.id].notes.trim())
									)
								)
							)
						)
			)
		);
	};
	render();
	return { refresh: render };
}
