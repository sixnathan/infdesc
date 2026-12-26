// Settings dialog, keyboard-shortcut help, and the progress actions (export / import / erase).
import { h, icon } from '../dom.js';
import { t } from '../i18n.js';
import { settings, setSetting, exportProgress, parseImport, mergeProgress, eraseProgress } from '../store.js';
import { game } from '../game.js';
import { modal, confirm, toast } from './modal.js';
import { syncState, onSync, syncNow, enableSync, disableSync, newCode, validCode } from '../sync.js';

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
					toggle('vim', t('settings.vim'), t('settings.vim.help'))
				),
				h(
					'fieldset',
					h('legend', t('settings.rules')),
					seg('rules', [['regular', t('settings.rules.regular')], ['relaxed', t('settings.rules.relaxed')]]),
					h('p.help', t('settings.rules.help')),
					toggle('showLocked', t('settings.showLocked')),
					toggle('gymAnyOrder', t('settings.gymAnyOrder'), t('settings.gymAnyOrder.help'))
				),
				h('fieldset', h('legend', t('settings.accessibility')), toggle('reduceMotion', t('settings.motion'))),
				h('fieldset', h('legend', t('settings.privacy')), toggle('shareProofs', t('settings.shareProofs'), t('settings.shareProofs.help'))),
				cloudSection(),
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

// ---- cloud backup ----------------------------------------------------------------------------
const ago = (ms) => {
	const s = Math.round((Date.now() - ms) / 1000);
	if (s < 45) return t('cloud.justNow');
	if (s < 3600) return t('cloud.minutesAgo', { n: Math.max(1, Math.round(s / 60)) });
	if (s < 86400) return t('cloud.hoursAgo', { n: Math.round(s / 3600) });
	return new Date(ms).toLocaleDateString();
};
const groups = (code) => code.match(/.{1,6}/g).join(' ');

function cloudSection() {
	const box = h('fieldset.cloud', h('legend', t('cloud.title')));
	const body = h('div');
	box.append(body);
	const render = (st = syncState()) => {
		body.replaceChildren();
		if (!st.code) {
			body.append(
				h('p.help', t('cloud.offHelp')),
				h(
					'div.button-row',
					h('button.btn.primary', { type: 'button', on: { click: turnOn } }, icon('upload', 16), t('cloud.turnOn')),
					h('button.btn', { type: 'button', on: { click: useCode } }, t('cloud.useCode'))
				)
			);
			return;
		}
		const line = st.busy ? t('cloud.syncing') : st.error ? t('cloud.failed', { error: st.error }) : st.syncedAt ? t('cloud.savedAt', { when: ago(st.syncedAt) }) : t('cloud.notYet');
		body.append(
			h('p.help', t('cloud.onHelp')),
			h(
				'div.cloud-code',
				h('code', groups(st.code)),
				h(
					'button.btn.btn-sm',
					{ type: 'button', on: { click: () => navigator.clipboard?.writeText(st.code).then(() => toast(t('cloud.copied'))) } },
					t('cloud.copy')
				)
			),
			h(`p.cloud-status${st.error ? '.is-error' : ''}`, line),
			h(
				'div.button-row',
				h('button.btn', { type: 'button', disabled: st.busy, on: { click: () => syncNow() } }, icon('refresh', 16), t('cloud.syncNow')),
				h('button.btn', { type: 'button', on: { click: turnOff } }, t('cloud.turnOff'))
			)
		);
	};
	async function turnOn() {
		const st = await enableSync(newCode());
		toast(st.error ? t('cloud.failed', { error: st.error }) : t('cloud.on'), st.error ? 'error' : undefined);
	}
	async function useCode() {
		const input = h('input.cloud-input', { type: 'text', placeholder: t('cloud.codePlaceholder'), autocomplete: 'off', spellcheck: false });
		const ok = await confirm({ title: t('cloud.useCodeTitle'), body: h('div', h('p', t('cloud.useCodeBody')), input), ok: t('cloud.useCodeOk') });
		if (!ok) return;
		const code = input.value.replace(/\s+/g, '');
		if (!validCode(code)) return toast(t('cloud.badCode'), 'error');
		const st = await enableSync(code);
		toast(st.error ? t('cloud.failed', { error: st.error }) : t('cloud.joined'), st.error ? 'error' : undefined);
	}
	async function turnOff() {
		if (!(await confirm({ title: t('cloud.turnOffTitle'), body: t('cloud.turnOffBody'), ok: t('cloud.turnOff') }))) return;
		disableSync();
	}
	render();
	const off = onSync(render);
	// Stop listening once the dialog is gone.
	const watch = setInterval(() => {
		if (!box.isConnected) {
			off();
			clearInterval(watch);
		} else if (!syncState().busy) render();
	}, 30_000);
	return box;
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
	const code = syncState().code;
	const body = code ? h('span', t('progress.eraseBody'), ' ', t('progress.eraseCloud'), h('code.cloud-inline', groups(code))) : t('progress.eraseBody');
	if (!(await confirm({ title: t('progress.eraseTitle'), body, ok: t('progress.eraseConfirm'), danger: true }))) return;
	// With cloud backup on, the next sync would bring everything back: erasing stops it here.
	disableSync();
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
