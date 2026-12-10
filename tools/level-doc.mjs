// Builds the Lean document the browser checks for one level. Plain ES module with no imports, so
// that both Node (tools/extract.mjs, tools/check-content.mjs) and the web bundle can use it.
//
// Layout (every level of a world has the same header, so switching level is a didChange):
//
//   import GameKit
//   import <world imports, one per line>
//   set_option linter.all false               -- no style lints in a game (and none on the reference)
//   <level preamble, verbatim>
//   #game_provided axiom <name> <binders> : <statement>
//                       -- one per earlier level with `provides: true` that this level may use
//                       -- (proved by its own level); skipped silently if it does not elaborate
//   #game_mode strict|relaxed
//   #game_tactics <allowed tactic keywords>
//   #game_locked <locked theorems>            -- unknown names are ignored
//   #game_reference
//   theorem <name> <binders> : <statement> := by
//     <sample solution, with its hints>
//
//   theorem <name> <binders> : <statement> := by
//     <player's proof, every line indented by 2 spaces; `sorry` if empty>
//
// The player's proof starts at line `proofLine` (0-based) and column `proofColumn` (2): a position
// (line l, column c) in the player's text is (proofLine + l, proofColumn + c) in the document, for
// lines of the player's text; diagnostics before `proofLine` are not the player's (show them as an
// internal error if any is an error).
//
// Messages from GameKit in the player's theorem (info severity):
//   `[hints] <json>`  one per proof step: JSON array of {id, hidden, text} for the hints whose goal
//                     pattern matches the main goal after that step (also at `by` for the initial
//                     goal, and on an empty range at the start of each tactic block; after a
//                     step that ends a bullet, its end has the bullet's inner state and the
//                     following lines the state after the bullet, like Lean's goal view). For the
//                     cursor, use the `[hints]` message with the greatest end position <= cursor.
//   `[solved]`        on the theorem name: no error, no parse error and no `sorry`.
// Strip these from the messages shown to the player.

export const PROOF_INDENT = 2;

/** The theorem's signature as written: `name binders : statement`. */
export function signature(level) {
	const t = level.theorem;
	return `${t.name}${t.binders ? ' ' + t.binders : ''} : ${t.statement}`;
}

export function indentProof(text, indent = PROOF_INDENT) {
	const pad = ' '.repeat(indent);
	const body = text.replace(/\r\n?/g, '\n').replace(/\s+$/, '');
	if (body.trim() === '') return { text: pad + 'sorry', empty: true };
	return { text: body.split('\n').map((l) => (l.trim() === '' ? '' : pad + l)).join('\n'), empty: false };
}

/**
 * @param game  game.json contents
 * @param levelId
 * @param proof the player's proof text (tactics, not indented); empty means `sorry`
 * @param options.mode 'strict' | 'relaxed'
 * @returns {{text: string, proofLine: number, proofColumn: number, theoremLine: number,
 *            header: string, emptyProof: boolean}}
 */
export function buildLevelDocument(game, levelId, proof = '', { mode = 'strict' } = {}) {
	const level = game.levels.find((l) => l.id === levelId);
	if (!level) throw new Error(`unknown level ${levelId}`);
	const world = game.worlds.find((w) => w.id === level.world);
	const header = ['import GameKit', ...world.imports.map((m) => `import ${m}`)].join('\n');
	const parts = [header, 'set_option linter.all false'];
	if (level.preamble.trim()) parts.push(level.preamble.trim());
	for (const id of level.provided_before ?? []) {
		const other = game.levels.find((l) => l.id === id);
		if (other) parts.push(`#game_provided axiom ${signature(other)}`);
	}
	parts.push(`#game_mode ${mode === 'relaxed' ? 'relaxed' : 'strict'}`);
	parts.push(wrap('#game_tactics', level.allowed_tactics.map(tacticToken)));
	parts.push(wrap('#game_locked', level.locked_theorems));
	parts.push(`#game_reference\ntheorem ${signature(level)} := by\n${indentProof(level.solution).text}`);
	const before = parts.join('\n') + '\n\n';
	const theoremLine = before.split('\n').length - 1;
	const player = indentProof(proof);
	const text = `${before}theorem ${signature(level)} := by\n${player.text}\n`;
	return {
		text,
		header,
		theoremLine,
		proofLine: theoremLine + signature(level).split('\n').length, // statements may span lines
		proofColumn: PROOF_INDENT,
		emptyProof: player.empty
	};
}

// Tactic names that are not plain identifiers (`contrapose!`) are written as string literals.
function tacticToken(t) {
	return /^[A-Za-z_][A-Za-z0-9_']*$/.test(t) ? t : JSON.stringify(t);
}

// `#game_tactics a b c` on lines of moderate length (continuation lines indented).
function wrap(cmd, items) {
	const lines = [];
	let cur = cmd;
	for (const it of items) {
		if (cur.length + it.length + 1 > 100) {
			lines.push(cur);
			cur = '  ' + it;
		} else cur += ' ' + it;
	}
	lines.push(cur);
	return lines.join('\n');
}

/** Parses the GameKit messages of a level document: hints per step and the solved flag. */
export function parseGameMessages(diagnostics) {
	const hints = [];
	let solved = false;
	const others = [];
	for (const d of diagnostics) {
		const msg = typeof d.message === 'string' ? d.message : (d.data ?? '');
		if (msg.startsWith('[hints] ')) {
			try {
				hints.push({ range: d.range, hints: JSON.parse(msg.slice(8)) });
			} catch {
				others.push(d);
			}
		} else if (msg === '[solved]') solved = true;
		else others.push(d);
	}
	return { hints, solved, others };
}

/** The hints for a cursor position {line, character}: from the step ending last at or before it. */
export function hintsAt(hintSteps, pos) {
	const le = (a, b) => a.line < b.line || (a.line === b.line && a.character <= b.character);
	let best = null;
	for (const s of hintSteps) {
		if (!le(s.range.end, pos)) continue;
		if (!best || le(best.range.end, s.range.end)) best = s;
	}
	return best ? best.hints : [];
}
