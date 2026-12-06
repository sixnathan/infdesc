// Lean-aware editing for CodeMirror: indentation that knows Lean's block openers, and Lean's
// brackets (shared with lean.sixnathan.com's editor).
import { EditorState } from '@codemirror/state';
import { indentService, bracketMatching, getIndentUnit } from '@codemirror/language';
import { closeBrackets } from '@codemirror/autocomplete';

const BRACKETS = '()[]{}⟨⟩⦃⦄«»⟦⟧';

// ---------- indentation ----------
// A new line continues the indentation of the last non-blank line above it, one step deeper when
// that line opens a block: it ends with `by`, `:=`, `where`, `do`, `then`, `else`, `from`, `calc`,
// `try`, `=>`/`↦` (cases, match alternatives, `fun`), or an open bracket. A focusing dot (`·`)
// puts the lines after it under the tactic it starts.
const OPENS_BLOCK = /(?:(?:^|[^\w'.])(?:by|where|do|then|else|from|calc|try)|:=|=>|↦|[([{⟨⦃])\s*$/u;
function stripComment(text) {
	// Drop a trailing `-- comment`, ignoring "--" inside strings.
	let inString = false;
	for (let i = 0; i < text.length - 1; i++) {
		const c = text[i];
		if (c === '"' && text[i - 1] !== '\\') inString = !inString;
		else if (!inString && c === '-' && text[i + 1] === '-') return text.slice(0, i);
	}
	return text;
}
// A line that leaves a bracket open (`exact foo (bar`) continues on the next one, indented.
const OPEN = '([{⟨⦃«⟦';
const CLOSE = ')]}⟩⦄»⟧';
function bracketDepth(code) {
	let depth = 0;
	let inString = false;
	for (let i = 0; i < code.length; i++) {
		const c = code[i];
		if (inString) {
			if (c === '\\') i++;
			else if (c === '"') inString = false;
		} else if (c === '"') inString = true;
		else if (OPEN.includes(c)) depth++;
		else if (CLOSE.includes(c)) depth--;
	}
	return depth;
}
export const leanIndent = indentService.of((cx, pos) => {
	let line = cx.lineAt(pos, -1);
	if (line.from === pos && line.text === cx.state.doc.lineAt(pos).text) {
		// Re-indenting an existing line: look at the one above it.
		if (pos === 0) return 0;
		line = cx.lineAt(pos - 1, -1);
	}
	while (!line.text.trim() && line.from > 0) line = cx.lineAt(line.from - 1, -1);
	if (!line.text.trim()) return 0;
	const unit = getIndentUnit(cx.state);
	const base = /^\s*/.exec(line.text)[0].length;
	const code = stripComment(line.text).trimEnd();
	const bullet = /^(\s*)[·.](?:\s|$)/.exec(code);
	if (OPENS_BLOCK.test(code) || bracketDepth(code) > 0) return (bullet ? bullet[1].length + 2 : base) + unit;
	if (bullet) return bullet[1].length + 2;
	return base;
});

// ---------- Lean's brackets ----------
export const leanBrackets = [
	bracketMatching({ brackets: BRACKETS }),
	closeBrackets(),
	// No auto-closing quote: Lean names end in ' (h', f'').
	EditorState.languageData.of(() => [{ closeBrackets: { brackets: ['(', '[', '{', '"', '⟨', '⦃', '«', '⟦'], before: ')]}"⟩⦄»⟧:;,' } }])
];
