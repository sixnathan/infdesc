// In-page dialogs (no window.confirm): confirm(), a generic modal(), and toast().
import { h, icon } from '../dom.js';
import { t } from '../i18n.js';

/** Opens a modal <dialog>; `build(close)` returns its body. Resolves with the value passed to close. */
export function modal({ title, build, className = '', labelledBy }) {
	return new Promise((resolve) => {
		const id = `dlg-${Math.random().toString(36).slice(2, 8)}`;
		const dialog = h(`dialog.dialog${className ? '.' + className : ''}`, { 'aria-labelledby': labelledBy ?? id });
		const close = (value) => {
			dialog.close();
			resolve(value);
		};
		dialog.append(
			h('div.dialog-head', h('h2', { id }, title), h('button.icon', { type: 'button', 'aria-label': t('settings.close'), on: { click: () => close(undefined) } }, icon('x'))),
			build(close)
		);
		dialog.addEventListener('click', (e) => {
			if (e.target === dialog) close(undefined);
		});
		dialog.addEventListener('close', () => {
			dialog.remove();
			resolve(undefined);
		});
		document.body.append(dialog);
		dialog.showModal();
	});
}

/** Resolves true if confirmed. */
export function confirm({ title, body, ok = t('modal.ok'), danger = false }) {
	return modal({
		title,
		className: 'confirm',
		build: (close) => {
			const okBtn = h(`button.btn${danger ? '.danger' : '.primary'}`, { type: 'button', on: { click: () => close(true) } }, ok);
			queueMicrotask(() => (danger ? cancel : okBtn).focus());
			const cancel = h('button.btn', { type: 'button', on: { click: () => close(false) } }, t('modal.cancel'));
			return h('div.dialog-body', h('p', body), h('div.dialog-actions', cancel, okBtn));
		}
	}).then((v) => v === true);
}

let toastBox;
export function toast(text, kind = 'info') {
	toastBox ??= document.body.appendChild(h('div.toasts', { role: 'status', 'aria-live': 'polite' }));
	const el = h(`div.toast.toast-${kind}`, text);
	toastBox.append(el);
	setTimeout(() => el.classList.add('out'), 2600);
	setTimeout(() => el.remove(), 3000);
}
