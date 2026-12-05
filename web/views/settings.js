// Settings dialog, keyboard-shortcut help, and the progress actions (export / import / erase).
import { h, icon } from '../dom.js';
import { t } from '../i18n.js';
import { settings, setSetting, exportProgress, parseImport, mergeProgress, eraseProgress } from '../store.js';
import { game } from '../game.js';
import { modal, confirm, toast } from './modal.js';

function seg(name, options) {
	return h(
		'div.seg',
		{ role: 'radiogroup' },
		options.map(([value, label]) =>
			h(
				'label',
				h('input', { type: 'radio', name, value, checked: String(settings[name]) === value, on: { change: () => setSetting(name, name === 'fontSize' ? Number(value) : value) } }),
				label
			)
		)
	);
}

function toggle(name, label, help) {
	return h(
		'label.row',
		h('span', label, help ? h('span.help', help) : null),
		h('input', { type: 'checkbox', role: 'switch', checked: !!settings[name], on: { change: (e) => setSetting(name, e.target.checked) } })
	);
}

export function openSettings() {
	return modal({
		title: t('settings.title'),
		className: 'settings',
		build: () =>
			h(
				'div.dialog-body',
				h('fieldset', h('legend', t('settings.theme')), seg('theme', [['light', t('settings.theme.light')], ['dark', t('settings.theme.dark')], ['system', t('settings.theme.system')]])),
				h(
					'fieldset',
					h('legend', t('settings.mode')),
					seg('mode', [['editor', t('level.mode.editor')], ['typewriter', t('level.mode.typewriter')]]),
					h('p.help', t('settings.mode.help'))
				),
				h(
					'fieldset',
					h('legend', t('settings.editor')),
					h(
						'label.row',
						t('settings.fontSize'),
						h(
							'select',
							{ on: { change: (e) => setSetting('fontSize', Number(e.target.value)) } },
							[12, 13, 14, 15, 16, 18, 20].map((n) => h('option', { value: n, selected: settings.fontSize === n }, `${n}px`))
						)
					),
					toggle('vim', t('settings.vim'))
				),
				h(
					'fieldset',
					h('legend', t('settings.rules')),
					seg('rules', [['regular', t('settings.rules.regular')], ['relaxed', t('settings.rules.relaxed')]]),
					h('p.help', t('settings.rules.help')),
					toggle('showLocked', t('settings.showLocked'))
				),
				h('fieldset', h('legend', t('settings.accessibility')), toggle('reduceMotion', t('settings.motion'))),
				h(
					'fieldset',
					h('legend', t('settings.progress')),
					h('p.help', t('settings.progress.help')),
					h(
						'div.button-row',
						h('button.btn', { type: 'button', on: { click: downloadProgress } }, icon('download', 16), t('settings.export')),
						h('button.btn', { type: 'button', on: { click: importProgress } }, icon('upload', 16), t('settings.import')),
						h('button.btn.danger-outline', { type: 'button', on: { click: eraseAll } }, icon('trash', 16), t('settings.erase'))
					)
				)
			)
	});
}

export function downloadProgress() {
	const blob = new Blob([exportProgress(game?.hash)], { type: 'application/json' });
	const a = h('a', { href: URL.createObjectURL(blob), download: `infdesc-progress-${new Date().toISOString().slice(0, 10)}.json` });
	document.body.append(a);
	a.click();
	a.remove();
	setTimeout(() => URL.revokeObjectURL(a.href), 1000);
	toast(t('progress.exported'));
}

export function importProgress() {
	const input = h('input', { type: 'file', accept: 'application/json,.json', style: { display: 'none' } });
	input.addEventListener('change', async () => {
		const file = input.files?.[0];
		input.remove();
		if (!file) return;
		let incoming;
		try {
			incoming = parseImport(await file.text());
		} catch {
			toast(t('progress.importFailed'), 'error');
			return;
		}
		const n = Object.keys(incoming.levels).length;
		if (!(await confirm({ title: t('progress.importTitle'), body: t('progress.importBody', { n }), ok: t('progress.importConfirm') }))) return;
		mergeProgress(incoming);
		toast(t('progress.imported', { n }));
	});
	document.body.append(input);
	input.click();
}

export async function eraseAll() {
	if (!(await confirm({ title: t('progress.eraseTitle'), body: t('progress.eraseBody'), ok: t('progress.eraseConfirm'), danger: true }))) return;
	eraseProgress();
	toast(t('progress.erased'));
}

export function openShortcuts() {
	const mod = /Mac|iPhone|iPad/.test(navigator.platform) ? '⌘' : 'Ctrl';
	const rows = [
		[['Enter'], t('keys.run')],
		[['Shift', 'Enter'], t('keys.newline')],
		[['↑'], t('keys.history')],
		[[mod, 'Z'], t('keys.undo')],
		[['Alt', '←'], t('keys.levelNav')],
		[['/'], t('keys.inventory')],
		[['?'], t('keys.help')],
		[['Esc'], t('keys.escape')],
		[['\\to'], t('keys.abbrev')]
	];
	return modal({
		title: t('keys.title'),
		className: 'shortcuts',
		build: () =>
			h(
				'div.dialog-body',
				h(
					'table.keys',
					h(
						'tbody',
						rows.map(([keys, label]) =>
							h(
								'tr',
								h(
									'td',
									keys.map((k, i) => [i ? '+' : null, h('kbd', k)])
								),
								h('td', label)
							)
						)
					)
				)
			)
	});
}
