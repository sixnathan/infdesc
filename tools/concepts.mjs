// Lean syntax that a proof can need beyond tactics, theorems and definitions: `fun`, ⟨⟩, `.1`,
// plugging a type into a ∀, ... Each concept names the story level that teaches it (in its intro,
// conclusion or hints) and a test on a proof's text (hints and comments removed).
//
// tools/extract.mjs uses these to (1) warn when a story level uses a concept before the level
// that teaches it is reachable, and (2) give every gym problem the story levels it needs
// (`requires` in game.json), together with the levels that introduce its tactics and theorems.
// Plain module with no imports.

const TYPES = '(?:ℕ|ℤ|ℚ|ℝ|Bool|Unit|Empty|Prop|\\(Fin \\d+\\))';
// Patterns on the left of `obtain … :=`, after `rintro`, `rcases … with` are destructuring, not terms.
const withoutPatterns = (s) => s.replace(/\b(obtain|rcases|rintro|cases'|intro|choose)\b[^\n]*?(:=|$)/gm, '$1 _ $2').replace(/\bwith\s+⟨[^\n]*/g, 'with _');

export const CONCEPTS = [
	{ id: 'bullets', title: '`·` for each goal', taught: 'propositional.and-intro', test: (s) => /^\s*·/m.test(s) },
	{ id: 'anonymous-constructor', title: 'Building with ⟨ ⟩', taught: 'propositional.and-intro', test: (s) => /⟨/.test(withoutPatterns(s)) },
	{ id: 'and-projection', title: '`h.1` and `h.2`', taught: 'propositional.and-elim', test: (s) => /(?:(?<![\w.])[a-z]\w*'?|\))\.(1|2|left|right)\b/.test(s) },
	{ id: 'ex-falso-term', title: '`h.elim` from `False`', taught: 'propositional.exfalso', test: (s) => /\.elim\b|\babsurd\b|False\.elim/.test(s) },
	{ id: 'iff-projection', title: '`h.mp` and `h.mpr`', taught: 'equivalence.iff-elim', test: (s) => /(?:(?<![\w.])[a-z]\w*'?|\))\.(mp|mpr)\b/.test(s) },
	{ id: 'rfl-term', title: '`rfl` as a proof', taught: 'numbers.rfl', test: (s) => /(exact|:=|\(|,|\s)rfl\b/.test(s.replace(/^\s*rfl\s*$/gm, '')) },
	{ id: 'set-builder', title: '`{x | P x}`', taught: 'sets.set-builder', test: (s) => /\{\s*\w+\s*(:[^|{}]*)?\|/.test(s) },
	{ id: 'lambda', title: '`fun x ↦ …`', taught: 'propositional.not-intro', test: (s) => /\bfun\b|λ/.test(s) },
	{ id: 'composition', title: '`g ∘ f`', taught: 'functions.comp', test: (s) => /∘/.test(s) },
	{ id: 'by-term', title: '`(by …)` inside a term', taught: 'numbers.norm-num', test: (s) => /\(by\b/.test(s) },
	{ id: 'symm-trans', title: '`h.symm`, `h.trans`', taught: 'numbers.rfl', test: (s) => /(?:(?<![\w.])[a-z]\w*'?|\))\.(symm|trans)\b/.test(s) },
	{ id: 'tactic-combinator', title: '`t <;> u`', taught: 'propositional.by-cases', test: (s) => /<;>/.test(s) },
	{ id: 'type-argument', title: 'A type or relation as an argument', taught: 'relations.every-relation', test: (s) => new RegExp(`(?<![\\w.])[hH]\\w*\\s+${TYPES}(?![\\w])`).test(s) }
];

/** The proof text a concept test reads: no hints, no comments. */
export const proofText = (solution) =>
	solution
		.split('\n')
		.filter((x) => !/^\s*(·\s*)?hint\b/.test(x))
		.join('\n')
		.replace(/--.*$/gm, '')
		.replace(/\/-[\s\S]*?-\//g, '');

export const conceptsIn = (solution) => {
	const s = proofText(solution ?? '');
	return CONCEPTS.filter((c) => c.test(s)).map((c) => c.id);
};
