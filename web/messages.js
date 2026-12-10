// Reads GameKit's protocol out of Lean's diagnostics. This is the only module that knows it:
//   [hints] [{"id":0,"hidden":false,"text":"..."}, ...]   info at a tactic step (or the `by`):
//                                                          the hints for the goal after that step
//   [hint:<id>:<0|1>] <text>                               older form, one hint per message
//   [solved]                                               info: the theorem is proved
// Rule violations (GameKit.Rules) are errors in regular mode and warnings in relaxed mode.

const SEV = { 1: 'error', 2: 'warning', 3: 'info', 4: 'hint' };

const RULE_RE = /is not available in this level|is locked in this level|is disabled in this level|not unlocked|not available in this game/i;
const SORRY_RE = /declaration uses 'sorry'|declaration uses `sorry`/;
const UNSOLVED_RE = /^unsolved goals/;

/**
 * Splits diagnostics into
 *   hints:    [{ range, hints: [{ id, hidden, text }] }]  (protocol messages, in document order)
 *   messages: [{ severity, message, range, rule, sorry, unsolved }]  (what the player sees)
 *   solvedFlag: true if GameKit said `[solved]`, null if the protocol's flag is absent
 */
export function parseDiagnostics(diags) {
	const hints = [];
	const messages = [];
	let solvedFlag = null;
	const legacy = new Map();
	for (const d of diags) {
		const msg = d.message ?? '';
		if (d.severity === 3 || d.severity === 4) {
			if (msg.startsWith('[hints]')) {
				let list = [];
				try {
					list = JSON.parse(msg.slice(7).trim());
				} catch {}
				hints.push({ range: d.range, hints: list.map((x, i) => ({ id: x.id ?? i, hidden: !!x.hidden, text: String(x.text ?? '') })) });
				continue;
			}
			const m = /^\[hint:([^:\]]+):([01])\]\s?([\s\S]*)$/.exec(msg);
			if (m) {
				const k = `${d.range.start.line}:${d.range.start.character}:${d.range.end.line}:${d.range.end.character}`;
				if (!legacy.has(k)) {
					const entry = { range: d.range, hints: [] };
					legacy.set(k, entry);
					hints.push(entry);
				}
				legacy.get(k).hints.push({ id: m[1], hidden: m[2] === '1', text: m[3] });
				continue;
			}
			if (msg.trim() === '[solved]') {
				solvedFlag = true;
				continue;
			}
		}
		messages.push({
			severity: SEV[d.severity] ?? 'info',
			message: msg,
			range: d.range,
			rule: RULE_RE.test(msg),
			sorry: SORRY_RE.test(msg),
			unsolved: UNSOLVED_RE.test(msg)
		});
	}
	hints.sort((a, b) => cmp(a.range.end, b.range.end));
	messages.sort((a, b) => cmp(a.range.start, b.range.start));
	return { hints, messages, solvedFlag };
}

export const cmp = (a, b) => a.line - b.line || a.character - b.character;

/**
 * The verdict for a whole document:
 *   'solved'     no errors, no sorry, no rule warnings (and GameKit's flag, when it reports one)
 *   'ruleBroken' the proof is complete but uses tactics/theorems the level does not allow (relaxed)
 *   'unsolved'   otherwise
 * `inProof(range)` says whether a range lies in the player's theorem (other parts are ignored for
 * warnings, but any error anywhere means not solved).
 */
export function verdict(parsed, inProof = () => true, { gamekit = true } = {}) {
	const { messages, solvedFlag } = parsed;
	// With GameKit, only its `[solved]` flag counts: an empty diagnostics set (Lean publishes one
	// before the real results) must never pass for a solution.
	if (gamekit && solvedFlag !== true) return 'unsolved';
	if (messages.some((m) => m.severity === 'error')) return 'unsolved';
	if (messages.some((m) => m.sorry && inProof(m.range))) return 'unsolved';
	// With GameKit's linter active (it reports hints at every step), trust its `[solved]` flag.
	if (parsed.hints.length && solvedFlag !== true) return 'unsolved';
	if (messages.some((m) => m.rule && inProof(m.range))) return 'ruleBroken';
	return 'solved';
}

/** The hints entry that applies at `pos`: the one with the greatest end at or before it. */
export function hintsAt(hints, pos) {
	let best = null;
	for (const h of hints) if (cmp(h.range.end, pos) <= 0) best = h;
	return best;
}
