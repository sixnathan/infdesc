// Typewriter mode: the proof as a list of executed steps plus one tactic input. Each step can be
// selected to inspect the goals after it; "edit from here" takes a step back into the input.
// The level view does the Lean work through the callbacks.
import { h, icon, clear } from '../dom.js';
import { t } from '../i18n.js';
import { highlightLean, renderMarkdown } from '../markdown.js';
import { leanMessage } from './goals.js';
import { attachAbbrev, finishAbbrev } from '../abbrev-input.js';

/** Proof text -> steps: a step starts at each unindented non-blank line; indented lines continue it. */
export function splitSteps(proof) {
	const steps = [];
	for (const line of dedent(proof.replace(/\t/g, '  ')).split('\n')) {
		if (!line.trim()) {
			if (steps.length) steps[steps.length - 1] += '\n';
			continue;
		}
		if (/^\s/.test(line) && steps.length) steps[steps.length - 1] += '\n' + line;
		else steps.push(line.trimStart());
	}
	return steps.map((s) => s.replace(/\s+$/, ''));
}
export const joinSteps = (steps) => steps.join('\n');

/** Removes the indentation all non-blank lines share (a proof pasted or typed indented). */
export function dedent(text) {
	const ls = text.split('\n');
	const ind = Math.min(...ls.filter((l) => l.trim()).map((l) => l.length - l.trimStart().length));
	return Number.isFinite(ind) && ind > 0 ? ls.map((l) => l.slice(ind)).join('\n') : text;
}

const history = [];

export function createTypewriter(root, cb) {
	let steps = [];
	let selected = 0; // 0 = initial goal, i = after step i
	let busy = false;
	let solved = false;
	let hIndex = -1;
	let draft = '';

	const list = h('ol.tw-steps', { 'aria-label': t('tw.steps') });
	const error = h('div.tw-error', { role: 'alert', hidden: true });
	const input = h('textarea.tw-input', {
		rows: 1,
		placeholder: t('tw.placeholder'),
		'aria-label': t('tw.input'),
		spellcheck: false,
		autocapitalize: 'off',
		autocomplete: 'off',
		autocorrect: 'off',
		enterkeyhint: 'go'
	});
	const run = h('button.btn.primary.tw-run', { type: 'button', title: `${t('tw.run')} (Enter)` }, icon('play', 14), h('span', t('tw.run')));
	const undo = h('button.btn.tw-undo', { type: 'button', title: t('tw.undoLast'), 'aria-label': t('tw.undoLast') }, icon('undo', 16));
	const inputRow = h('div.tw-input-row', h('span.tw-prompt', { 'aria-hidden': 'true' }, '›'), input, undo, run);
	const scroller = h('div.tw-scroll', list);
	clear(root, h('div.tw', scroller, error, inputRow, h('p.tw-help', t('tw.multiline'))));
	attachAbbrev(input);

	const grow = () => {
		input.style.height = 'auto';
		input.style.height = `${Math.min(input.scrollHeight, 200)}px`;
	};
	input.addEventListener('input', () => {
		grow();
		if (!error.hidden && !input.value.trim()) hideError();
	});

	async function submit() {
		finishAbbrev(input);
		const text = dedent(input.value.replace(/\s+$/, ''));
		if (!text.trim() || busy) return;
		history.push(text);
		hIndex = -1;
		setBusy(true);
		const res = await cb.onSubmit(text);
		setBusy(false);
		if (res?.ok) {
			input.value = '';
			grow();
			hideError();
		} else if (res?.messages) showError(res.messages);
		// A solved level moves focus to its "next" button; otherwise keep typing.
		if (!solved) input.focus();
	}

	input.addEventListener('keydown', (e) => {
		if (e.key === 'Enter' && !e.shiftKey && !e.isComposing) {
			e.preventDefault();
			submit();
		} else if ((e.key === 'z' || e.key === 'Z') && (e.ctrlKey || e.metaKey) && !input.value) {
			e.preventDefault();
			if (steps.length && !busy) cb.onUndo();
		} else if (e.key === 'ArrowUp' && !input.value.slice(0, input.selectionStart).includes('\n') && history.length) {
			e.preventDefault();
			if (hIndex === -1) draft = input.value;
			hIndex = hIndex === -1 ? history.length - 1 : Math.max(0, hIndex - 1);
			input.value = history[hIndex];
			grow();
		} else if (e.key === 'ArrowDown' && hIndex !== -1 && !input.value.slice(input.selectionEnd).includes('\n')) {
			e.preventDefault();
			hIndex++;
			if (hIndex >= history.length) {
				hIndex = -1;
				input.value = draft;
			} else input.value = history[hIndex];
			grow();
		}
	});
	run.addEventListener('click', submit);
	undo.addEventListener('click', () => !busy && steps.length && cb.onUndo());

	function setBusy(b) {
		busy = b;
		root.classList.toggle('busy', b);
		run.disabled = b;
		undo.disabled = b || !steps.length;
	}

	function showError(messages) {
		const guidance = messages.every((m) => m.guidance);
		clear(
			error,
			guidance ? null : h('p.tw-error-title', icon('alert', 14), t('tw.failed')),
			messages.map((m) => (m.guidance ? h('div.tw-guidance', renderMarkdown(m.message)) : h('div.tw-msg', leanMessage(m.message))))
		);
		error.classList.toggle('is-guidance', guidance);
		error.hidden = false;
	}
	function hideError() {
		error.hidden = true;
		clear(error);
	}

	function renderSteps() {
		const row = (i, content, status) =>
			h(
				`li.tw-step${i === selected ? '.selected' : ''}${status ? '.st-' + status : ''}`,
				h(
					'button.tw-step-main',
					{ type: 'button', 'aria-pressed': String(i === selected), on: { click: () => select(i) } },
					h('span.tw-num', i === 0 ? '' : String(i)),
					content
				),
				i > 0
					? h('button.icon.tw-edit', { type: 'button', title: t('tw.retryFrom'), 'aria-label': `${t('tw.retryFrom')} (${t('tw.step', { n: i })})`, on: { click: () => !busy && cb.onEditFrom(i) } }, icon('edit', 14))
					: null
			);
		clear(
			list,
			row(0, h('span.tw-start', t('tw.start')), null),
			steps.map((s, i) => row(i + 1, h('code.tw-code', highlightLean(s.text)), s.status))
		);
		undo.disabled = busy || !steps.length;
	}

	function select(i) {
		selected = i;
		for (const [j, li] of [...list.children].entries()) {
			li.classList.toggle('selected', j === i);
			li.firstChild.setAttribute('aria-pressed', String(j === i));
		}
		cb.onSelect(i);
	}

	return {
		/** steps: [{ text, status: 'ok' | 'warning' | 'error' }] */
		setSteps(next, sel = next.length) {
			steps = next;
			selected = Math.min(sel, steps.length);
			renderSteps();
			requestAnimationFrame(() => list.children[selected]?.scrollIntoView({ block: 'nearest' }));
		},
		setSolved(s) {
			solved = s;
			root.classList.toggle('solved', s);
		},
		setInput(text) {
			input.value = text;
			grow();
			input.focus();
			input.setSelectionRange(text.length, text.length);
		},
		get selected() {
			return selected;
		},
		get busy() {
			return busy;
		},
		hideError,
		showError,
		setBusy,
		focus: () => input.focus(),
		get solvedState() {
			return solved;
		}
	};
}
