// The proof editor (CodeMirror 6), loaded on demand. It holds only the player's proof; the level
// view maps positions between it and the Lean document.
import { EditorState, Compartment } from '@codemirror/state';
import { EditorView, keymap, lineNumbers, highlightActiveLine, highlightActiveLineGutter, drawSelection, hoverTooltip, placeholder } from '@codemirror/view';
import { defaultKeymap, history, historyKeymap, indentWithTab } from '@codemirror/commands';
import { syntaxHighlighting, HighlightStyle, indentOnInput } from '@codemirror/language';
import { setDiagnostics, lintGutter } from '@codemirror/lint';
import { closeBracketsKeymap } from '@codemirror/autocomplete';
import { searchKeymap, highlightSelectionMatches } from '@codemirror/search';
import { tags as tg } from '@lezer/highlight';
import { vim, Vim, getCM } from '@replit/codemirror-vim';
import { lean } from '../../runtime/lean-mode.js';
import { leanInput } from '../../runtime/abbrev.js';
import { leanIndent, leanBrackets } from '../../runtime/lean-editing.js';

const highlight = HighlightStyle.define([
	{ tag: tg.keyword, class: 'tok-kw' },
	{ tag: tg.atom, class: 'tok-tac' },
	{ tag: tg.comment, class: 'tok-comment' },
	{ tag: tg.string, class: 'tok-str' },
	{ tag: tg.number, class: 'tok-num' },
	{ tag: tg.meta, class: 'tok-meta' },
	{ tag: tg.typeName, class: 'tok-type' },
	{ tag: tg.operator, class: 'tok-op' }
]);

Vim.defineEx('write', 'w', () => {});

// The unnamed register shares the system clipboard, like Vim's clipboard=unnamedplus: yanks and
// deletes are copied out, and text copied elsewhere becomes what `p` pastes (only where the browser
// already lets the page read the clipboard: asking on every paste would be worse).
const registers = Vim.getRegisterController();
let lastWritten = null;
const pushText = registers.pushText.bind(registers);
registers.pushText = (name, operator, text, linewise, blockwise) => {
	// `dd` on the last line yields the newline before the line instead of the one after it, and `p`
	// would then paste a blank line too.
	if (linewise && text.startsWith('\n') && !text.endsWith('\n')) text = text.slice(1) + '\n';
	pushText(name, operator, text, linewise, blockwise);
	if (name && name !== '"') return;
	lastWritten = registers.unnamedRegister.toString();
	if (vimOn) navigator.clipboard?.writeText(lastWritten).catch(() => {});
};
let vimOn = false;
async function pullClipboard() {
	if (!vimOn) return;
	try {
		if ((await navigator.permissions.query({ name: 'clipboard-read' })).state !== 'granted') return;
		const text = await navigator.clipboard.readText();
		if (text && text !== lastWritten) {
			lastWritten = text;
			registers.unnamedRegister.setText(text, text.endsWith('\n'));
		}
	} catch {
		/* no permission */
	}
}
addEventListener('focus', pullClipboard);

/**
 * opts: { doc, placeholder, vim, onChange(text), onCursor(line0, col), hover(line0, col) ->
 *         Promise<{ value: markdown, from?: {line, col}, to?: {line, col} } | null>, renderHover(md) -> Node,
 *         onRun() (Ctrl/Cmd+Enter) }
 */
export function createEditor(parent, opts) {
	const vimC = new Compartment();
	const vimExt = (on) => ((vimOn = !!on), on ? vim({ status: true }) : []);
	let silent = false;

	const hover = hoverTooltip(
		async (view, pos) => {
			if (!opts.hover) return null;
			const line = view.state.doc.lineAt(pos);
			const res = await opts.hover(line.number - 1, pos - line.from);
			if (!res?.value) return null;
			const at = (p) => {
				if (!p) return pos;
				const l = view.state.doc.line(Math.min(Math.max(p.line + 1, 1), view.state.doc.lines));
				return Math.min(l.from + Math.max(p.col, 0), l.to);
			};
			return {
				pos: at(res.from),
				end: at(res.to),
				above: true,
				create: () => {
					const dom = document.createElement('div');
					dom.className = 'hover';
					dom.append(opts.renderHover(res.value));
					return { dom };
				}
			};
		},
		{ hoverTime: 300 }
	);

	const listener = EditorView.updateListener.of((u) => {
		if (u.docChanged && !silent) opts.onChange?.(u.state.doc.toString());
		if (u.selectionSet || u.docChanged) {
			u.view.dom.classList.toggle('has-selection', u.state.selection.ranges.some((r) => !r.empty));
			const head = u.state.selection.main.head;
			const line = u.state.doc.lineAt(head);
			opts.onCursor?.(line.number - 1, head - line.from);
		}
	});

	const extensions = () => [
		vimC.of(vimExt(opts.vim)),
		lineNumbers(),
		highlightActiveLineGutter(),
		highlightActiveLine(),
		history(),
		drawSelection(),
		indentOnInput(),
		leanIndent,
		leanBrackets,
		highlightSelectionMatches(),
		lintGutter(),
		lean,
		syntaxHighlighting(highlight),
		hover,
		listener,
		placeholder(opts.placeholder ?? ''),
		keymap.of([
			{ key: 'Mod-Enter', run: () => (opts.onRun?.(), true) },
			...closeBracketsKeymap,
			...defaultKeymap,
			...historyKeymap,
			...searchKeymap,
			indentWithTab
		]),
		EditorState.tabSize.of(2),
		EditorView.contentAttributes.of({ 'aria-label': opts.label ?? 'Proof', spellcheck: 'false', autocapitalize: 'off', autocorrect: 'off' }),
		leanInput
	];

	const view = new EditorView({ parent, state: EditorState.create({ doc: opts.doc ?? '', extensions: extensions() }) });

	return {
		view,
		get text() {
			return view.state.doc.toString();
		},
		/** Replaces the whole text (a level switch) without reporting a change; resets undo history. */
		setDoc(text) {
			silent = true;
			view.setState(EditorState.create({ doc: text, extensions: extensions() }));
			silent = false;
		},
		/** items: [{ line0, col0, line1, col1, severity, message }] in proof coordinates */
		setDiagnostics(items) {
			const doc = view.state.doc;
			const off = (line, col) => {
				const l = doc.line(Math.min(Math.max(line + 1, 1), doc.lines));
				return Math.min(l.from + Math.max(col, 0), l.to);
			};
			const ds = items
				.map((d) => {
					const from = off(d.line0, d.col0);
					let to = off(d.line1, d.col1);
					if (to <= from) to = Math.min(from + 1, doc.length);
					if (to <= from) return null;
					return { from, to, severity: d.severity === 'hint' ? 'info' : d.severity, message: d.message };
				})
				.filter(Boolean)
				.sort((a, b) => a.from - b.from);
			view.dispatch(setDiagnostics(view.state, ds));
		},
		/** Moves the caret without focusing the editor. */
		place(line0, col0) {
			const doc = view.state.doc;
			const l = doc.line(Math.min(Math.max(line0 + 1, 1), doc.lines));
			view.dispatch({ selection: { anchor: Math.min(l.from + Math.max(col0, 0), l.to) } });
		},
		goto(line0, col0) {
			const doc = view.state.doc;
			const l = doc.line(Math.min(Math.max(line0 + 1, 1), doc.lines));
			const pos = Math.min(l.from + Math.max(col0, 0), l.to);
			view.dispatch({ selection: { anchor: pos }, scrollIntoView: true });
			view.focus();
		},
		setVim(on) {
			opts.vim = on;
			view.dispatch({ effects: vimC.reconfigure(vimExt(on)) });
		},
		focus: () => view.focus(),
		get hasFocus() {
			return view.hasFocus;
		},
		/** Vim: a key pressed while nothing on the page takes text goes to the editor. */
		takeKey(e) {
			view.contentDOM.focus({ preventScroll: true });
			e.stopImmediatePropagation();
			// In insert mode the browser itself now types the character into the editor.
			if (getCM(view)?.state.vim?.insertMode && e.key.length === 1) return;
			e.preventDefault();
			view.contentDOM.dispatchEvent(new KeyboardEvent('keydown', { key: e.key, code: e.code, keyCode: e.keyCode, shiftKey: e.shiftKey, ctrlKey: e.ctrlKey, bubbles: true, cancelable: true }));
		},
		destroy: () => view.destroy()
	};
}
