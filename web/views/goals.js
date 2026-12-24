// Goal display: parses Lean's plain goal text (`$/lean/plainGoal`) into hypotheses and target,
// and renders them (one tab per goal when there are several).
import { h, icon, clear } from '../dom.js';
import { t } from '../i18n.js';
import { renderMarkdown } from '../markdown.js';

/** "case h\nx y : ℕ\nh : x = y\n⊢ y = x" -> { caseName, hyps: [{ names, type, value }], target } */
export function parseGoal(text) {
	const lines = text.split('\n');
	let caseName = null;
	const hyps = [];
	let target = null;
	let cur = null; // the entry continuation lines extend
	for (const line of lines) {
		if (caseName === null && !hyps.length && target === null && line.startsWith('case ')) {
			caseName = line.slice(5).trim();
			continue;
		}
		if (line.startsWith('⊢')) {
			target = { text: line.replace(/^⊢\s?/, '') };
			cur = target;
			continue;
		}
		if (/^\s/.test(line) && cur) {
			cur.text += '\n' + line;
			continue;
		}
		const m = /^(.+?) : ([\s\S]*)$/.exec(line);
		if (m && !/[:(]/.test(m[1])) {
			const [type, value] = splitValue(m[2]);
			cur = { names: m[1].split(/\s+/).filter(Boolean), text: type, value };
			hyps.push(cur);
		} else if (cur) cur.text += '\n' + line;
	}
	for (const h of hyps) {
		const [type, value] = splitValue(h.text);
		h.type = type;
		h.value = h.value ?? value;
	}
	return { caseName, hyps, target: target?.text ?? '' };
}

// `x : ℕ := 3` -> ['ℕ', '3'] (a `let` hypothesis).
function splitValue(s) {
	const i = s.indexOf(' := ');
	return i < 0 ? [s, null] : [s.slice(0, i), s.slice(i + 4)];
}

/**
 * Renders a goals result (`{ goals: string[] }` or null), like lean.nvim's infoview: a count, then
 * every goal (the first is the one the next tactic works on). opts: { solvedText (shown for no
 * goals), empty (shown when there is no result), remaining (goals still open elsewhere, listed
 * under the "no goals" line), closed (a goal was just solved and others are left) }
 */
export function renderGoals(result, opts = {}) {
	const wrap = h('div.goals-view');
	if (!result || !Array.isArray(result.goals)) {
		if (opts.empty) wrap.append(h('p.muted.goals-empty', opts.empty));
		return wrap;
	}
	if (!result.goals.length) {
		const rest = opts.remaining?.length ? opts.remaining : null;
		if (opts.neutral) wrap.append(h('div.goals-neutral', renderMarkdown(opts.solvedText)));
		else wrap.append(h(`div.goals-done${rest ? '.goals-case-done' : ''}`, rest ? null : icon('check', 18), h('span', opts.solvedText ?? t('goals.solved'))));
		if (opts.note) wrap.append(h('p.goals-note', renderMarkdown(opts.note)));
		if (rest) wrap.append(h('p.goals-count', t(rest.length === 1 ? 'goals.remainingOne' : 'goals.remaining', { n: rest.length })), ...rest.map((g) => goalEl(parseGoal(g))));
		return wrap;
	}
	if (opts.closed) wrap.append(h('div.goals-done.goals-case-done', h('span', t('goals.caseDone'))));
	if (result.goals.length > 1) wrap.append(h('p.goals-count', t('goals.count', { n: result.goals.length })));
	result.goals.forEach((g, i) => wrap.append(goalEl(parseGoal(g), i > 0)));
	return wrap;
}

/** One goal as a card (also used for the goals listed in an "unsolved goals" error). */
export function goalEl(g, later = false) {
	const box = h(`section.goal${later ? '.goal-later' : ''}`);
	if (g.caseName) box.append(h('div.goal-head', h('span.goal-case', `case ${g.caseName}`)));
	if (g.hyps.length) {
		if (!later) box.append(h('div.goal-label', t('goals.assumptions')));
		box.append(
			h(
				'ul.hyps',
				g.hyps.map((hy) =>
					h(
						'li.hyp',
						h('span.hyp-names', hy.names.map((n, i) => [i ? ' ' : null, h(`span.hyp-name${n.includes('✝') ? '.inaccessible' : ''}`, n)])),
						h('span.colon', ' : '),
						h('code.hyp-type', hy.type),
						hy.value ? [h('span.colon', ' := '), h('code.hyp-value', hy.value)] : null
					)
				)
			)
		);
	}
	if (!later) box.append(h('div.goal-label', t('goals.goal')));
	box.append(h('div.target', h('span.turnstile', { 'aria-label': t('goals.goal') }, '⊢'), h('code.target-type', g.target)));
	return box;
}

/** Lean's "unsolved goals\n<goal>\n\n<goal>…" message as goal cards, like the goal panel. */
export function goalsFromUnsolved(message) {
	return message
		.replace(/^unsolved goals\n?/, '')
		.split(/\n\n(?=\S)/)
		.filter((s) => s.trim());
}

/**
 * A Lean message laid out for reading: Lean indents the expressions inside its prose
 * ("The argument\n  h\nhas type\n  ¬∀ x, P x\n…"), so prose lines become text and indented
 * lines code; a trailing "context:" dump (the goal at the error) folds away.
 */
export function leanMessage(text) {
	const box = h('div.msg-body');
	let main = text.replace(/\[apply\] /g, '');
	let context = null;
	const k = main.indexOf('\ncontext:\n');
	if (k >= 0) [main, context] = [main.slice(0, k), main.slice(k + 10)];
	// A goal dumped inline (linarith's "failed" message: `case a`, hypotheses, `⊢ False`) folds too.
	const lines = main.split('\n');
	const g = lines.findIndex((l, i) => i > 0 && (/^case \S/.test(l) || /^[^\s:`]+(?: [^\s:`]+)* : \S/.test(l)) && lines.slice(i).some((x) => x.startsWith('⊢')));
	if (g > 0 && !context) {
		const end = lines.findIndex((l, i) => i >= g && l.startsWith('⊢'));
		context = lines.slice(g, end + 1).join('\n');
		main = [...lines.slice(0, g), ...lines.slice(end + 1)].join('\n').replace(/\n\s*failed\s*$/, '');
	}
	let code = null;
	for (const line of main.split('\n')) {
		if (/^\s{2,}\S/.test(line)) {
			if (!code) box.append((code = h('pre.msg-code')));
			code.textContent += (code.textContent ? '\n' : '') + line.replace(/^\s{2}/, '');
		} else if (line.trim()) {
			code = null;
			// `name` spans in Lean's prose are code.
			box.append(h('p.msg-prose', line.split(/(`[^`]+`)/).map((part) => (/^`[^`]+`$/.test(part) ? h('code', part.slice(1, -1)) : part))));
		}
	}
	if (context) box.append(h('details.msg-context', h('summary', t('msg.context')), h('div.msg-goals', goalEl(parseGoal(context)))));
	return box;
}
