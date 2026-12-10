// The Lean document for a level: header, rules, the reference solution (for hints) and the
// player's theorem with their proof. Every level of a world starts with the same header, so a
// level switch is one didChange.
//
// Returns { text, proofLine, indent, empty }:
//   proofLine  0-based line of the proof's first line in `text`
//   indent     columns each proof line is shifted by in `text`
//   empty      the player's proof is empty (the document has a placeholder instead)
//
// Built by tools/level-doc.mjs (shared with the extractor, so the browser checks exactly the
// documents the content checks use). The fallback below serves the bundled sample game and
// ?plain development builds without GameKit.
import { game, allowedTactics, lockedTheorems, worldImports } from './game.js';
import { isUnlockedByHand, progress } from './store.js';
import { makeHeader } from '../runtime/lean-service.js';
import { buildLevelDocument } from '../tools/level-doc.mjs';

const INDENT = 2;

// Without GameKit in the library (development builds), documents leave out everything GameKit
// provides: no hints, no rules, solved = no errors and no `sorry`.
export const plainMode = new URLSearchParams(location.search).has('plain');

export function levelImports(level) {
	const imports = worldImports(level.worldObj);
	return plainMode ? imports.filter((m) => m !== 'GameKit') : imports;
}

const indent = (text) =>
	text
		.split('\n')
		.map((l) => (l.trim() ? ' '.repeat(INDENT) + l : ''))
		.join('\n');

export function levelDocument(level, proof, { rules = 'regular' } = {}) {
	if (!plainMode && Array.isArray(game.raw?.levels) && level.raw?.theorem && typeof level.raw.theorem === 'object') {
		// Items unlocked by hand (relaxed rules) change the level's rules.
		let g = game.raw;
		if (progress.unlocked.length) {
			const patched = { ...level.raw, allowed_tactics: allowedTactics(level), locked_theorems: (level.raw.locked_theorems ?? []).filter((n) => !isUnlockedByHand('theorems', n)) };
			g = { ...g, levels: g.levels.map((x) => (x.id === level.id ? patched : x)) };
		}
		const d = buildLevelDocument(g, level.id, proof, { mode: rules === 'relaxed' ? 'relaxed' : 'strict' });
		return { text: d.text, proofLine: d.proofLine, theoremLine: d.theoremLine, indent: d.proofColumn, empty: d.emptyProof };
	}
	return fallbackDocument(level, proof, { rules });
}

function fallbackDocument(level, proof, { rules }) {
	const lines = [];
	lines.push(makeHeader(levelImports(level)).trimEnd());
	lines.push('');
	if (level.preamble.trim()) lines.push(level.preamble.trim(), '');
	const head = `theorem ${level.name} ${level.signature} := by`;
	if (!plainMode) {
		if (level.solution.trim()) lines.push('#game_reference', head, indent(level.solution.trim()), '');
		if (rules === 'relaxed') lines.push('#game_mode relaxed');
		lines.push(`#game_tactics ${allowedTactics(level).join(' ')}`.trimEnd());
		const locked = lockedTheorems(level);
		if (locked.length) lines.push(`#game_locked ${locked.join(' ')}`);
		lines.push('');
	}
	lines.push(head);
	const theoremLine = lines.join('\n').split('\n').length - 1;
	const body = proof.trim() ? proof.replace(/\s+$/, '') : 'skip';
	// Blank lines are kept, so editor lines map one to one onto document lines.
	lines.push(indent(body.replace(/\t/g, '  ')));
	const text = lines.join('\n') + '\n';
	const proofLine = theoremLine + 1;
	return { text, proofLine, indent: INDENT, empty: !proof.trim() };
}
