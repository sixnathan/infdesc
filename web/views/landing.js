// Landing page: title, "before you start", continue button, world overview, credits.
import { h, icon, clear } from '../dom.js';
import { t } from '../i18n.js';
import { game, continueLevel, hasProgress, worldStats, worldState, isSolved } from '../game.js';
import { href } from '../router.js';
import { onStatus } from '../lean.js';

export function renderLanding(main, { setCrumbs }) {
	setCrumbs([]);
	let unsub = null;
	const render = () => {
		unsub?.();
		const target = continueLevel();
		const started = hasProgress();
		const totalLevels = game.order.length;
		const solved = game.order.filter((l) => isSolved(l.id)).length;
		const status = h('p.lean-note');
		unsub = onStatus((s) => {
			status.textContent = s.phase === 'ready' ? t('app.poweredBy', { version: s.version ?? '4' }) : s.phase === 'unsupported' ? t('lean.unsupported', { what: s.error }) : '';
			status.classList.toggle('warn', s.phase === 'unsupported');
		});
		const primary = target
			? h(
					'a.btn.primary.btn-lg',
					{ href: href.level(target.id) },
					started ? t('app.continue') : t('app.start'),
					icon('arrowRight', 18)
				)
			: null;
		clear(
			main,
			h(
				'div.landing',
				h(
					'section.hero',
					h('p.eyebrow', t('app.subtitle')),
					h('h1', t('app.title')),
					h('div.cta', primary, h('a.btn.btn-lg', { href: href.map() }, icon('map', 18), t('app.map')), game.gym.length ? h('a.btn.btn-lg', { href: href.gym() }, icon('gym', 18), t('nav.gym')) : null),
					started && target ? h('p.continue-at', t('app.continueAt', { level: `${target.worldObj.title} · ${target.title}` })) : null,
					h(
						'p.stats',
						started ? t('app.statsSolved', { solved, levels: totalLevels }) : t('app.stats', { worlds: game.worlds.length, levels: totalLevels })
					),
					status
				),
				h(
					'aside.before',
					{ 'aria-labelledby': 'before-h' },
					h('h2#before-h', t('app.before')),
					h('ul', h('li', t('app.before1')), h('li', t('app.before2')), h('li', t('app.before3')))
				),
				h(
					'section.world-strip',
					{ 'aria-label': t('map.title') },
					h(
						'ol.world-cards',
						game.worlds.map((w) => {
							const st = worldStats(w);
							return h(
								'li',
								h(
									`a.world-card.state-${worldState(w)}`,
									{ href: href.world(w.id) },
									h('span.wc-chapter', w.chapter ? `§${w.chapter}` : '·'),
									h('span.wc-title', w.title),
									h('span.wc-bar', { role: 'img', 'aria-label': t('world.progress', st) }, h('span', { style: { width: `${st.total ? (100 * st.solved) / st.total : 0}%` } })),
									h('span.wc-count', `${st.solved}/${st.total}`)
								)
							);
						})
					)
				),
				h(
					'footer.site-footer',
					h(
						'p',
						...creditLine()
					),
					h('p', t('app.license'))
				)
			)
		);
	};
	render();
	return { refresh: render, destroy: () => unsub?.() };
}

export function creditLine() {
	const [before, after] = t('app.credit').split('{book}');
	return [before, h('a', { href: 'https://infinitedescent.org', target: '_blank', rel: 'noopener' }, h('cite', t('app.book'))), after];
}
