// Landing page: a title screen over the landscape, with the ways in, how it works on signs, and the credits.
import { h, icon, clear } from '../dom.js';
import { t } from '../i18n.js';
import { game, continueLevel, hasProgress } from '../game.js';
import { href } from '../router.js';
import { onStatus } from '../lean.js';

export function renderLanding(main, { setCrumbs }) {
	setCrumbs([]);
	let unsub = null;
	const render = () => {
		unsub?.();
		const target = continueLevel();
		const started = hasProgress();
		const status = h('p.lean-note.on-sky');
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
		// A title screen over the landscape: the name and the ways in on the sky; how it works on three
		// signs standing on the hills, the credits on a fourth.
		const step = (ic, key) => h('div.sign', h('div.sign-board.guide-sign', h('span.guide-mark', { 'aria-hidden': 'true' }, icon(ic, 18)), h('p', t(key))), h('div.sign-posts', { 'aria-hidden': 'true' }));
		clear(
			main,
			h(
				'div.home',
				h(
					'section.title-screen',
					h('h1.game-title', t('app.title')),
					h('div.cta', primary, h('a.btn.btn-lg', { href: href.map() }, icon('map', 18), t('app.map')), game.gym.length ? h('a.btn.btn-lg', { href: href.gym() }, icon('gym', 18), t('nav.gym')) : null),
					started && target ? h('p.continue-at.on-sky', t('app.continueAt', { level: `${target.worldObj.title} · ${target.title}` })) : null,
					status
				),
				h(
					'div.ground',
					h(
					'section.signs',
					{ 'aria-labelledby': 'guide-h' },
					h('h2#guide-h.sr-only', t('app.guide')),
					h('div.guide-signs', step('map', 'app.guide1'), step('edit', 'app.guide2'), step('check', 'app.guide3'))
				),
				h('footer.signpost', h('div.sign', h('div.sign-board', h('p', ...creditLine()), h('p', t('app.license'))), h('div.sign-posts', { 'aria-hidden': 'true' })))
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
