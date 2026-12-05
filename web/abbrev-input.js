// Lean's Unicode input (`\to` -> →) for plain <textarea>/<input> elements, with the same rules as
// the editor's (runtime/abbrev.js): an abbreviation is replaced once it is complete and nothing
// longer starts with it, when the next character cannot continue it, or on Space / Tab / Enter.
// (runtime/abbrev.js is not imported: it would pull CodeMirror into the level view's chunk.)
import table from '../runtime/abbreviations.json';

const keys = Object.keys(table).sort((a, b) => a.length - b.length || (a < b ? -1 : 1));

// Longest-prefix conversion, as in the Lean extension: "alp" -> "α", "alp7" -> "α7".
function replacementFor(abbrev) {
	if (!abbrev) return undefined;
	const match = keys.find((k) => k.startsWith(abbrev));
	if (match) return table[match];
	const head = replacementFor(abbrev.slice(0, -1));
	return head === undefined ? undefined : head + abbrev.slice(-1);
}

const hasPrefix = (p) => keys.some((k) => k.startsWith(p));
const uniqueComplete = (p) => p in table && keys.filter((k) => k.startsWith(p)).length === 1;

// The abbreviation being typed just before the caret: { start, abbrev } or null.
function pending(el) {
	const pos = el.selectionStart;
	if (pos !== el.selectionEnd) return null;
	const before = el.value.slice(0, pos);
	const i = before.lastIndexOf('\\');
	if (i < 0) return null;
	const abbrev = before.slice(i + 1);
	if (/\s/.test(abbrev)) return null;
	return { start: i, abbrev, end: pos };
}

function replace(el, p, keep = '') {
	const sym = replacementFor(p.abbrev);
	if (sym === undefined || !p.abbrev) return false;
	const text = sym.replace('$CURSOR', '');
	const caret = sym.includes('$CURSOR') ? p.start + sym.indexOf('$CURSOR') : p.start + text.length + keep.length;
	el.setRangeText(text + keep, p.start, p.end, 'end');
	el.setSelectionRange(caret, caret);
	el.dispatchEvent(new Event('input', { bubbles: true }));
	return true;
}

/** Finishes a pending abbreviation (on Enter, Tab or blur). Returns true if one was replaced. */
export function finishAbbrev(el) {
	const p = pending(el);
	return p ? replace(el, p) : false;
}

export function attachAbbrev(el) {
	el.addEventListener('beforeinput', (e) => {
		if (e.inputType !== 'insertText' || !e.data || e.data.length !== 1 || e.isComposing) return;
		const p = pending(el);
		if (!p) return;
		const next = p.abbrev + e.data;
		if (e.data !== '\\' && hasPrefix(next) && !/\s/.test(e.data)) {
			if (uniqueComplete(next)) {
				e.preventDefault();
				replace(el, { ...p, abbrev: next });
			}
			return;
		}
		// The character cannot continue the abbreviation: convert it, then type the character.
		if (p.abbrev && replacementFor(p.abbrev) !== undefined) {
			e.preventDefault();
			replace(el, p, e.data);
		}
	});
	el.addEventListener('keydown', (e) => {
		if (e.key === 'Tab' && !e.shiftKey && pending(el)?.abbrev) {
			if (finishAbbrev(el)) e.preventDefault();
		}
	});
	el.addEventListener('blur', () => finishAbbrev(el));
}
