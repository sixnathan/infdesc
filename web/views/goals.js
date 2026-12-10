// Goal display: parses Lean's plain goal text (`$/lean/plainGoal`) into hypotheses and target,
// and renders them (one tab per goal when there are several).
import { h, icon, clear } from '../dom.js';
import { t } from '../i18n.js';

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
 * Renders a goals result (`{ goals: string[] }` or null). Several goals get tabs
 * ("Active goal", "Goal 2", …). opts: { solvedText, empty } (empty: shown when there is no result; nothing by default)
 */
export function renderGoals(result, opts = {}) {
	const wrap = h('div.goals-view');
	if (!result || !Array.isArray(result.goals)) {
		if (opts.empty) wrap.append(h('p.muted.goals-empty', opts.empty));
		return wrap;
	}
	if (!result.goals.length) {
		wrap.append(h('div.goals-done', icon('check', 18), h('span', opts.solvedText ?? t('goals.solved'))));
		return wrap;
	}
	const goals = result.goals.map(parseGoal);
	if (goals.length === 1) {
		wrap.append(goalEl(goals[0]));
		return wrap;
	}
	const id = `g${Math.random().toString(36).slice(2, 7)}`;
	const panel = h('div.goal-panel', { role: 'tabpanel', id: `${id}-p` });
	const tabs = h('div.goal-tabs', { role: 'tablist', 'aria-label': t('level.goals') });
	const select = (i, focus = false) => {
		[...tabs.children].forEach((b, j) => {
			b.setAttribute('aria-selected', String(i === j));
			b.tabIndex = i === j ? 0 : -1;
		});
		clear(panel, goalEl(goals[i]));
		if (focus) tabs.children[i].focus();
	};
	goals.forEach((g, i) =>
		tabs.append(
			h(
				'button.goal-tab',
				{
					type: 'button',
					role: 'tab',
					'aria-controls': `${id}-p`,
					on: {
						click: () => select(i),
						keydown: (e) => {
							const d = { ArrowRight: 1, ArrowLeft: -1 }[e.key];
							if (d) select((i + d + goals.length) % goals.length, true);
						}
					}
				},
				i === 0 ? t('goals.main') : t('goals.goalN', { n: i + 1 }),
				g.caseName ? h('span.goal-tab-case', g.caseName) : null
			)
		)
	);
	wrap.append(tabs, panel);
	select(0);
	return wrap;
}

/** One goal as a card (also used for the goals listed in an "unsolved goals" error). */
export function goalEl(g) {
	const box = h('section.goal');
	if (g.caseName) box.append(h('div.goal-head', h('span.goal-case', `case ${g.caseName}`)));
	if (g.hyps.length) {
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
	box.append(h('div.target', h('span.turnstile', { 'aria-label': t('goals.goal') }, '⊢'), h('code.target-type', g.target)));
	return box;
}

/** Lean's "unsolved goals\n<goal>\n\n<goal>…" message as goal cards, like the goal panel. */
export function unsolvedGoals(message) {
	const body = message.replace(/^unsolved goals\n?/, '');
	const goals = body.split(/\n\n(?=\S)/).filter((s) => s.trim());
	return h('div.msg-goals', goals.map((s) => goalEl(parseGoal(s))));
}
