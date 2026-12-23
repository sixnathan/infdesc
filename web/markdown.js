// A small Markdown renderer for level texts, hints and inventory docs. It builds DOM nodes (never
// innerHTML from content), so game text cannot inject markup.
//
// Supported: headings, paragraphs, emphasis, inline code, fenced code (Lean highlighted), lists
// (nested by indentation), block quotes, rules, links, simple tables, and math: $…$ and $$…$$.
// Math goes through renderMath() only; it turns common TeX into Unicode. With KaTeX added to the
// project, renderMath() is the one place to switch over.
import { h } from './dom.js';
import { t } from './i18n.js';

// ---- math -----------------------------------------------------------------------------------------
const TEX = {
	to: '→', rightarrow: '→', Rightarrow: '⇒', implies: '⇒', leftarrow: '←', gets: '←', Leftarrow: '⇐', iff: '⟺', Leftrightarrow: '⇔', leftrightarrow: '↔',
	mapsto: '↦', land: '∧', wedge: '∧', lor: '∨', vee: '∨', neg: '¬', lnot: '¬', forall: '∀', exists: '∃', nexists: '∄', in: '∈', notin: '∉', ni: '∋',
	subseteq: '⊆', subset: '⊂', supseteq: '⊇', supset: '⊃', subsetneq: '⊊', cup: '∪', sqcup: '⊔', sqcap: '⊓', perp: '⊥', uparrow: '↑', downarrow: '↓', '!': '', ':': ' ', '>': ' ', bigsqcup: '⨆', uplus: '⊎', oplus: '⊕', otimes: '⊗', triangleq: '≜', coloneqq: '≔', lt: '<', gt: '>', cap: '∩', bigcup: '⋃', bigcap: '⋂', setminus: '∖', emptyset: '∅', varnothing: '∅',
	le: '≤', leq: '≤', ge: '≥', geq: '≥', ne: '≠', neq: '≠', approx: '≈', equiv: '≡', cong: '≅', sim: '∼', simeq: '≃', mid: '∣', nmid: '∤', divides: '∣',
	times: '×', cdot: '·', circ: '∘', pm: '±', mp: '∓', div: '÷', infty: '∞', sum: '∑', prod: '∏', int: '∫', partial: '∂', nabla: '∇', sqrt: '√',
	ldots: '…', cdots: '⋯', dots: '…', vdots: '⋮', langle: '⟨', rangle: '⟩', lfloor: '⌊', rfloor: '⌋', lceil: '⌈', rceil: '⌉', top: '⊤', bot: '⊥', vdash: '⊢', models: '⊨',
	alpha: 'α', beta: 'β', gamma: 'γ', delta: 'δ', epsilon: 'ϵ', varepsilon: 'ε', zeta: 'ζ', eta: 'η', theta: 'θ', iota: 'ι', kappa: 'κ', lambda: 'λ', mu: 'μ', nu: 'ν',
	xi: 'ξ', pi: 'π', rho: 'ρ', sigma: 'σ', tau: 'τ', phi: 'ϕ', varphi: 'φ', chi: 'χ', psi: 'ψ', omega: 'ω', Gamma: 'Γ', Delta: 'Δ', Theta: 'Θ', Lambda: 'Λ', Pi: 'Π', Sigma: 'Σ', Phi: 'Φ', Psi: 'Ψ', Omega: 'Ω',
	aleph: 'ℵ', ell: 'ℓ', quad: ' ', qquad: '  ', ',': ' ', ';': ' ', ' ': ' ', '{': '{', '}': '}', '|': '‖', lvert: '|', rvert: '|', vert: '|', lVert: '‖', rVert: '‖',
	colon: ':', dagger: '†', star: '⋆', ast: '∗', triangle: '△', square: '□', checkmark: '✓', mod: 'mod', bmod: 'mod', gcd: 'gcd', lcm: 'lcm', max: 'max', min: 'min', sup: 'sup', inf: 'inf',
	lim: 'lim', limsup: 'lim sup', liminf: 'lim inf', log: 'log', ln: 'ln', exp: 'exp', sin: 'sin', cos: 'cos', tan: 'tan', det: 'det', dim: 'dim', ker: 'ker', deg: 'deg',
	left: '', right: '', big: '', Big: '', bigg: '', Bigg: '', bigl: '', bigr: '', Bigl: '', Bigr: '', biggl: '', biggr: '', middle: '', displaystyle: '', textstyle: '', limits: '', nolimits: ''
};
const BB = { N: 'ℕ', Z: 'ℤ', Q: 'ℚ', R: 'ℝ', C: 'ℂ', P: 'ℙ', F: '𝔽' };
const SUP = { 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹', '+': '⁺', '-': '⁻', '=': '⁼', '(': '⁽', ')': '⁾', n: 'ⁿ', i: 'ⁱ', k: 'ᵏ', m: 'ᵐ', '∗': '*', c: 'ᶜ', T: 'ᵀ' };
const SUB = { 0: '₀', 1: '₁', 2: '₂', 3: '₃', 4: '₄', 5: '₅', 6: '₆', 7: '₇', 8: '₈', 9: '₉', '+': '₊', '-': '₋', '=': '₌', '(': '₍', ')': '₎', n: 'ₙ', i: 'ᵢ', j: 'ⱼ', k: 'ₖ', m: 'ₘ', a: 'ₐ', e: 'ₑ', o: 'ₒ', x: 'ₓ', r: 'ᵣ', t: 'ₜ', s: 'ₛ', p: 'ₚ', l: 'ₗ' };

// TeX ignores spaces in math and spaces relations and binary operators itself.
const REL = new Set('→⇒←⇐⟺⇔↔↦∈∉∋⊆⊂⊇⊃⊊≤≥≠≈≡≢≅∼≃∣∤=<>⊢⊨:'.split(''));
const BIN = new Set('∧∨×·∘±∓÷∪∩∖+−'.split(''));
const spaced = (v) => (REL.has(v) ? `\u2004${v}\u2004` : BIN.has(v) ? `\u2005${v}\u2005` : v);

// Reads one TeX argument at i: {…} or a single token. Returns [text, nextIndex].
function arg(src, i) {
	while (src[i] === ' ') i++;
	if (src[i] === '{') {
		let depth = 1;
		let j = i + 1;
		while (j < src.length && depth) {
			if (src[j] === '{') depth++;
			else if (src[j] === '}') depth--;
			j++;
		}
		return [src.slice(i + 1, j - 1), j];
	}
	if (src[i] === '\\') {
		const m = /^\\([a-zA-Z]+|.)/.exec(src.slice(i));
		return [m[0], i + m[0].length];
	}
	return [src[i] ?? '', i + 1];
}

const WORDS = new Set('if and or then for all is so So true false divide divides mod gcd lcm min max'.split(' '));
// What a minus sign follows when it is a sign (-1) and not a subtraction.
const UNARY = /(?:^|[(\[{,=<>+*|:^_]|\\(?:le|leq|ge|geq|ne|neq|lt|gt|equiv|approx|cdot|times|to|mapsto|implies|iff|in|mid|quad|left\(|ldots,))\s*$/;

/** TeX → nodes: Unicode symbols, italic letters, sub/superscripts, fractions. */
function texNodes(src) {
	const out = [];
	let text = '';
	const flush = () => {
		if (text) out.push(document.createTextNode(text));
		text = '';
	};
	let i = 0;
	while (i < src.length) {
		const c = src[i];
		if (c === '\\') {
			const m = /^\\([a-zA-Z]+|.)/.exec(src.slice(i));
			const name = m[1];
			i += m[0].length;
			if (name === 'mathbin' || name === 'mathrel' || name === 'mathop' || name === 'mathbb' || name === 'mathbf' || name === 'mathcal' || name === 'mathrm' || name === 'text' || name === 'textrm' || name === 'operatorname' || name === 'mathit' || name === 'mathsf' || name === 'textbf' || name === 'emph') {
				const [a, j] = arg(src, i);
				i = j;
				if (name === 'mathbin' || name === 'mathrel' || name === 'mathop') {
					flush();
					out.push(h('span', ' ', ...texNodes(a), ' '));
				} else if (name === 'mathbb') text += [...a].map((ch) => BB[ch] ?? ch).join('');
				else if (name === 'text' || name === 'textrm' || name === 'operatorname' || name === 'mathrm') {
					flush();
					out.push(h('span.m-up', a));
				} else if (name === 'mathbf' || name === 'textbf') {
					flush();
					out.push(h('b', ...texNodes(a)));
				} else {
					flush();
					out.push(h('span', ...texNodes(a)));
				}
			} else if (name === 'frac' || name === 'dfrac' || name === 'tfrac' || name === 'binom') {
				const [a, j] = arg(src, i);
				const [b, k] = arg(src, j);
				i = k;
				flush();
				if (name === 'binom') out.push(h('span.m-binom', h('span.m-paren', '('), h('span.m-frac', h('span.m-num', ...texNodes(a)), h('span.m-den', ...texNodes(b))), h('span.m-paren', ')')));
				else out.push(h('span.m-frac', h('span.m-num', ...texNodes(a)), h('span.m-den', ...texNodes(b))));
			} else if (name === 'pmod') {
				const [a, j] = arg(src, i);
				i = j;
				flush();
				out.push(h('span.m-up', ' (mod '), ...texNodes(a), h('span.m-up', ')'));
			} else if (name === 'sqrt') {
				const [a, j] = arg(src, i);
				i = j;
				flush();
				out.push(h('span', '√', h('span.m-sqrt', ...texNodes(a))));
			} else if (name === 'overline' || name === 'bar') {
				const [a, j] = arg(src, i);
				i = j;
				flush();
				out.push(h('span.m-over', ...texNodes(a)));
			} else if (name === 'not') {
				const [a, j] = arg(src, i);
				i = j;
				const sym = a.startsWith('\\') ? (TEX[a.slice(1)] ?? a) : a;
				text += sym === '∈' ? '∉' : sym === '≡' ? spaced('≢') : sym === '=' ? '≠' : sym === '⊆' ? '⊈' : sym + '̸';
			} else if (name in TEX) {
				const v = TEX[name];
				// Operator names stay upright, with a thin space after.
				if (/^[a-z]{2,}/.test(v) && v !== 'mod') {
					flush();
					out.push(h('span.m-up', v));
					text += ' ';
				} else if (v === 'mod') {
					flush();
					out.push(h('span.m-up', ' mod '));
				} else text += spaced(v);
			} else text += name;
		} else if (c === '^' || c === '_') {
			const [a, j] = arg(src, i + 1);
			i = j;
			const map = c === '^' ? SUP : SUB;
			const plain = a.startsWith('\\') ? (TEX[a.slice(1)] ?? a.slice(1)) : a;
			if ([...plain].every((ch) => map[ch])) text += [...plain].map((ch) => map[ch]).join('');
			else {
				flush();
				out.push(h(c === '^' ? 'sup' : 'sub', ...texNodes(a)));
			}
		} else if (c === '{' || c === '}') {
			i++;
		} else if (c === '~') {
			text += ' ';
			i++;
		} else if (/[a-zA-Z]/.test(c)) {
			flush();
			let j = i;
			while (j < src.length && /[a-zA-Z]/.test(src[j])) j++;
			// Letters are variables, also side by side (a product such as `ax`); only words stay upright.
			const word = src.slice(i, j);
			out.push(WORDS.has(word) ? h('span.m-up', word) : h('i', word));
			i = j;
		} else if (c === ' ' || c === '\n' || c === '\t') {
			i++;
		} else if (c === ',') {
			text += ',\u2006';
			i++;
		} else if (c === '-' && UNARY.test(src.slice(0, i))) {
			text += '−';
			i++;
		} else if (REL.has(c) || BIN.has(c) || c === '-') {
			text += spaced(c === '-' ? '−' : c);
			i++;
		} else {
			text += c;
			i++;
		}
	}
	flush();
	return out;
}

export function renderMath(tex, display = false) {
	const el = h(display ? 'div.math.math-display' : 'span.math', ...texNodes(tex.trim()));
	el.setAttribute('role', 'math');
	el.setAttribute('aria-label', tex.trim());
	return el;
}

// ---- Lean code (static highlighting) ---------------------------------------------------------------
const KW = new Set(
	'theorem lemma def example abbrev instance structure class inductive where with match fun let have show from by at in if then else do return for namespace section end open variable universe import deriving extends calc noncomputable set_option local sorry obtain suffices'.split(' ')
);
const TAC = new Set(
	'rfl simp intro intros apply exact refine constructor cases induction rw rewrite omega decide trivial assumption contradiction exfalso use left right unfold specialize obtain rcases rintro repeat first try all_goals any_goals case next funext ext congr calc subst norm_num simp_all simpa linarith nlinarith positivity ring push push_neg contrapose by_contra by_cases tauto choose dsimp change gcongr field_simp interval_cases norm_cast push_cast exact_mod_cast'.split(' ')
);

export function highlightLean(code) {
	const frag = document.createDocumentFragment();
	const re = /(--[^\n]*|\/-[\s\S]*?-\/)|("(?:[^"\\]|\\.)*")|([A-Za-z_À-ɏͰ-Ͽ][\w'!?.À-ɏͰ-Ͽ₀-ₜ]*)|(\d+)/g;
	let last = 0;
	for (const m of code.matchAll(re)) {
		if (m.index > last) frag.append(code.slice(last, m.index));
		const [w] = m;
		let cls = null;
		if (m[1]) cls = 'tok-comment';
		else if (m[2]) cls = 'tok-str';
		else if (m[3] && code[m.index - 1] !== '.') cls = KW.has(w) ? 'tok-kw' : TAC.has(w) ? 'tok-tac' : null;
		frag.append(cls ? h(`span.${cls}`, w) : w);
		last = m.index + w.length;
	}
	frag.append(code.slice(last));
	return frag;
}

// ---- inline ---------------------------------------------------------------------------------------
const INLINE = /(`+)([\s\S]*?[^`])\1(?!`)|\$\$([^$]+)\$\$|\$([^$\s](?:[^$]*[^$\s])?)\$|\*\*([^*]+)\*\*|__([^_]+)__|\*([^*\s][^*]*)\*|(?<![\w])_([^_\s][^_]*)_(?![\w])|\[([^\]]+)\]\(([^)\s]+)\)|<(https?:\/\/[^>\s]+)>|( {2,}|\\)\n/g;

export function inline(text, opts = {}) {
	const out = [];
	let last = 0;
	for (const m of text.matchAll(INLINE)) {
		if (m.index > last) out.push(text.slice(last, m.index));
		last = m.index + m[0].length;
		if (m[1]) {
			const code = m[2].replace(/^ (.*) $/, '$1');
			out.push(h(/^\\\S+$/.test(code) ? 'code.key' : 'code', code));
		}
		else if (m[3] !== undefined) out.push(renderMath(m[3], true));
		else if (m[4] !== undefined) out.push(renderMath(m[4]));
		else if (m[5] !== undefined || m[6] !== undefined) out.push(h('strong', ...inline(m[5] ?? m[6], opts)));
		else if (m[7] !== undefined || m[8] !== undefined) out.push(h('em', ...inline(m[7] ?? m[8], opts)));
		else if (m[9] !== undefined) out.push(link(m[9], m[10], opts));
		else if (m[11]) out.push(link(m[11], m[11], opts));
		else if (m[12]) out.push(h('br'));
	}
	if (last < text.length) out.push(text.slice(last));
	return out;
}

function link(label, href, opts) {
	const safe = /^(https?:|#|mailto:|\/)/.test(href) ? href : '#';
	const external = /^https?:/.test(safe);
	return h('a', { href: safe, target: external ? '_blank' : null, rel: external ? 'noopener' : null }, ...inline(label, opts));
}

// ---- blocks ---------------------------------------------------------------------------------------
// ```example: `goal --- tactics --- result`, the result being goals separated by blank lines, or
// `done`. Checked against Lean by tools/check-docs.mjs.
export function workedExample(code) {
	const [before, typed, after = ''] = code.split(/\n---\n/);
	const pre = (s) => h('pre.code', h('code', highlightLean(s)));
	const row = (label, cls, ...els) => h(`div.worked-row${cls}`, h('span.worked-label', label), ...els);
	return h(
		'div.worked',
		// What is on screen before: the hypotheses, then the goal (the lines from ⊢ on).
		...(() => {
			const lines = before.split('\n');
			const at = lines.findIndex((l) => l.startsWith('⊢'));
			const hyps = at < 0 ? [] : lines.slice(0, at).filter((l) => l.trim());
			const goal = at < 0 ? lines : lines.slice(at);
			const many = goal.filter((l) => l.startsWith('⊢')).length > 1;
			return [hyps.length ? row(t('example.hyps'), '.worked-hyps', pre(hyps.join('\n'))) : null, row(t(many ? 'example.goals' : 'example.goal'), '', pre(goal.join('\n')))];
		})(),
		row(t('example.type'), '.worked-type', pre(typed)),
		after.trim() === 'done' ? row(t('example.after'), '.worked-done', h('span', t('example.done'))) : row(t('example.after'), '', after.split(/\n\s*\n/).map(pre))
	);
}

export function renderMarkdown(md, opts = {}) {
	const root = h('div.md');
	const lines = (md ?? '').replace(/\r\n?/g, '\n').split('\n');
	blocks(lines, root, opts);
	return root;
}

function blocks(lines, parent, opts) {
	let i = 0;
	let para = [];
	const endPara = () => {
		if (para.length) {
			// A definition needs no label: its term is in italics. (The marker stays in the source:
			// tools/extract.mjs finds the glossary's definitions by it.)
			const text = para.join('\n').replace(/^\*\*Definition(?: \([^)]*\))?\.\*\*\s+/, '');
			// `**Label.** text`: a run-in label; ``Type `\x` for y.``: a key tip (see style.css).
			const cls = /^\*\*[^*]+[.:]\*\*\s/.test(text) ? 'p.runin' : /^Type `\\[^`]+`/.test(text) && text.length < 90 ? 'p.keytip' : 'p';
			parent.append(h(cls, ...inline(text, opts)));
		}
		para = [];
	};
	while (i < lines.length) {
		const line = lines[i];
		let m;
		if ((m = /^(\s*)(```+|~~~+)\s*([\w-]*)/.exec(line))) {
			endPara();
			const fence = m[2];
			const lang = m[3];
			const body = [];
			i++;
			while (i < lines.length && !lines[i].trim().startsWith(fence)) body.push(lines[i++].slice(m[1].length));
			i++;
			const code = body.join('\n');
			if (lang === 'example') {
				parent.append(workedExample(code));
				continue;
			}
			const el = h('code', { class: lang ? `lang-${lang}` : null });
			if (!lang || /^lean/.test(lang)) el.append(highlightLean(code));
			else el.textContent = code;
			parent.append(h('pre.code', el));
			continue;
		}
		if (/^\s*\$\$/.test(line)) {
			endPara();
			let tex = line.replace(/^\s*\$\$/, '');
			if (tex.includes('$$')) {
				parent.append(renderMath(tex.replace(/\$\$\s*$/, ''), true));
				i++;
				continue;
			}
			i++;
			while (i < lines.length && !lines[i].includes('$$')) tex += '\n' + lines[i++];
			if (i < lines.length) tex += '\n' + lines[i++].replace(/\$\$.*$/, '');
			parent.append(renderMath(tex, true));
			continue;
		}
		if ((m = /^(#{1,6})\s+(.*?)\s*#*\s*$/.exec(line))) {
			endPara();
			const level = Math.min(6, m[1].length + (opts.headingOffset ?? 1));
			parent.append(h(`h${level}`, ...inline(m[2], opts)));
			i++;
			continue;
		}
		if (/^\s*([-*_])(\s*\1){2,}\s*$/.test(line)) {
			endPara();
			parent.append(h('hr'));
			i++;
			continue;
		}
		if (/^\s*>/.test(line)) {
			endPara();
			const body = [];
			while (i < lines.length && /^\s*>/.test(lines[i])) body.push(lines[i++].replace(/^\s*> ?/, ''));
			const q = h('blockquote');
			blocks(body, q, opts);
			parent.append(q);
			continue;
		}
		if (/^\s*\|.*\|\s*$/.test(line) && i + 1 < lines.length && /^\s*\|[\s:|-]+\|\s*$/.test(lines[i + 1])) {
			endPara();
			const cells = (l) => l.trim().replace(/^\||\|$/g, '').split('|').map((c) => c.trim());
			const head = cells(line);
			i += 2;
			const rows = [];
			while (i < lines.length && /^\s*\|/.test(lines[i])) rows.push(cells(lines[i++]));
			parent.append(
				h('div.table-wrap', h('table', h('thead', h('tr', head.map((c) => h('th', ...inline(c, opts))))), h('tbody', rows.map((r) => h('tr', r.map((c) => h('td', ...inline(c, opts))))))))
			);
			continue;
		}
		if ((m = /^(\s*)([-*+]|\d+[.)])\s+/.exec(line))) {
			endPara();
			const ordered = /\d/.test(m[2]);
			const base = m[1].length;
			const list = h(ordered ? 'ol' : 'ul');
			if (ordered && parseInt(m[2]) !== 1) list.setAttribute('start', parseInt(m[2]));
			while (i < lines.length) {
				const im = /^(\s*)([-*+]|\d+[.)])\s+(.*)$/.exec(lines[i]);
				if (!im || im[1].length !== base || /\d/.test(im[2]) !== ordered) break;
				const item = [im[3]];
				const contentIndent = im[1].length + im[2].length + 1;
				i++;
				while (i < lines.length) {
					const l = lines[i];
					if (!l.trim()) {
						// A blank line continues the item only if the next line is indented.
						if (i + 1 < lines.length && /^\s+\S/.test(lines[i + 1]) && lines[i + 1].search(/\S/) >= Math.min(contentIndent, base + 2)) {
							item.push('');
							i++;
							continue;
						}
						break;
					}
					const ind = l.search(/\S/);
					if (ind <= base && /^(\s*)([-*+]|\d+[.)])\s+/.test(l)) break;
					if (ind < Math.min(contentIndent, base + 2) && /^(\s*)([-*+]|\d+[.)])\s+/.test(l)) break;
					item.push(l.slice(Math.min(ind, contentIndent)));
					i++;
				}
				const li = h('li');
				if (item.length === 1 || !item.some((l) => /^\s*([-*+]|\d+[.)])\s+|^```/.test(l) || !l.trim())) li.append(...inline(item.join('\n'), opts));
				else blocks(item, li, opts);
				list.append(li);
			}
			parent.append(list);
			continue;
		}
		if (!line.trim()) {
			endPara();
			i++;
			continue;
		}
		para.push(line.trim());
		i++;
	}
	endPara();
}
