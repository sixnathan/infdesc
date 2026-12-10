// The level page, three columns: introduction and hints (left), statement, proof (editor or
// typewriter) and goals (centre), inventory (right). The side columns are resizable and
// collapsible; on narrow screens the columns become tabs. One instance stays mounted while the player moves
// between levels; a level switch swaps the content and replaces Lean's document (no restart when
// the imports are the same).
import { h, icon, clear, debounce } from '../dom.js';
import { t } from '../i18n.js';
import { settings, setSetting, progress, levelProgress, saveProof, markSolved, markUnsolved, setLast, hintsRevealed, revealHint, setWorldGoAhead, on as onStore } from '../store.js';
import { game, isSolved, needsRecheck, prevLevel, nextLevel, worldRecommended, missingPrereqs, childWorlds, worldImports } from '../game.js';
import { href, go } from '../router.js';
import { renderMarkdown, highlightLean } from '../markdown.js';
import { levelDocument, levelImports, plainMode } from '../leveldoc.js';
import { parseDiagnostics, verdict as judge, hintsAt, cmp } from '../messages.js';
import { check, edit, processed, goalsAt, hoverAt, needsRestart, packInfo, onStatus, leanText, leanVersion, onDiagnostics, prefetch } from '../lean.js';
import { renderGoals, leanMessage, goalsFromUnsolved } from './goals.js';
import { createTypewriter, splitSteps, joinSteps } from './typewriter.js';
import { createInventory } from './inventory.js';
import { levelList, worldNames } from './map.js';
import { confirm } from './modal.js';

let editorModule = null;
const loadEditor = () => (editorModule ??= import('./editor.js'));

export function mountLevel(main, firstId, { setCrumbs, setPageTools }) {
	main.className = 'page-level';

	// ---- skeleton ---------------------------------------------------------------------------------
	const guideBody = h('div.guide-body');
	const guideRail = h('button.rail', { type: 'button', title: t('panel.expand'), 'aria-label': `${t('panel.expand')}: ${t('level.intro')}`, on: { click: () => collapse('guide', false) } }, icon('right', 16), h('span', t('level.intro')));
	const guide = h(
		'aside.pane.pane-guide',
		{ 'aria-label': t('level.intro'), dataset: { pane: 'text' } },
		h('button.icon.collapse-btn.guide-collapse', { type: 'button', title: t('panel.collapse'), 'aria-label': t('panel.collapse'), on: { click: () => collapse('guide', true) } }, icon('left', 16)),
		guideBody,
		guideRail
	);

	const notices = h('div.notices');
	const statement = h('section.statement', { 'aria-label': t('level.statement') });
	const modeSeg = h('div.seg.seg-sm.mode-seg', { role: 'radiogroup', 'aria-label': t('level.mode.label') });
	const statusEl = h('span.check-status', { 'aria-live': 'polite' });
	const resetBtn = h('button.icon', { type: 'button', title: t('level.reset'), 'aria-label': t('level.reset') }, icon('refresh', 16));
	const toolbar = h('div.proof-toolbar', h('h2.sr-only', t('level.proof')), modeSeg, statusEl, resetBtn);
	const editorHost = h('div.editor-host');
	const twHost = h('div.tw-host');
	const messages = h('div.messages', { 'aria-label': t('level.messages') });
	const success = h('div.success', { hidden: true, role: 'status' });
	const overlay = h('div.lean-overlay', { hidden: true });
	const proofBody = h('div.proof-body', editorHost, twHost, overlay);
	const goalsTitle = h('span.panel-sub');
	const goalsBody = h('div.goals-body');
	const goalsSection = h('section.goals-section', { 'aria-label': t('level.goals') }, h('div.panel-head', h('h2', icon('target', 16), t('level.goals')), goalsTitle), goalsBody);
	const splitGoals = h('div.split.split-y', { role: 'separator', 'aria-orientation': 'horizontal', tabindex: -1 });
	const lower = h('div.proof-lower', success, goalsSection, messages);
	const moreBelow = () => lower.classList.toggle('more-below', lower.scrollTop + lower.clientHeight < lower.scrollHeight - 4);
	lower.addEventListener('scroll', moreBelow, { passive: true });
	new ResizeObserver(moreBelow).observe(lower);
	new MutationObserver(() => requestAnimationFrame(moreBelow)).observe(lower, { childList: true, subtree: true, characterData: true });
	const proof = h('section.pane.pane-proof', { dataset: { pane: 'proof' } }, notices, statement, toolbar, proofBody, splitGoals, lower);

	const invRail = h('button.rail', { type: 'button', title: t('panel.expand'), 'aria-label': `${t('panel.expand')}: ${t('inv.title')}`, on: { click: () => collapse('inv', false) } }, icon('left', 16), h('span', t('inv.title')));
	const invPane = h('section.pane.pane-inv', { dataset: { pane: 'inventory' } });
	const side = h('div.side', invPane, invRail);
	const split1 = h('div.split.split-x', { role: 'separator', 'aria-orientation': 'vertical', tabindex: -1 });
	const split2 = h('div.split.split-x', { role: 'separator', 'aria-orientation': 'vertical', tabindex: -1 });

	const tabs = h(
		'nav.mobile-tabs',
		{ 'aria-label': t('level.mode.label') },
		['text', 'proof', 'inventory'].map((p) =>
			h('button', { type: 'button', dataset: { tab: p }, on: { click: () => setTab(p) } }, icon({ text: 'book', proof: 'edit', inventory: 'box' }[p], 18), h('span', t(`level.mobile.${p}`)))
		)
	);
	const drawer = h('div.drawer', { hidden: true });
	const page = h('div.level-page', guide, split1, proof, split2, side, tabs, drawer);
	clear(main, page);
	const setTab = (p) => {
		page.dataset.tab = p;
		for (const b of tabs.children) b.setAttribute('aria-current', String(b.dataset.tab === p));
	};
	setTab('proof');

	const layout = settings.layout ?? {};
	if (layout.guide) page.style.setProperty('--guide-w', `${layout.guide}px`);
	if (layout.side) page.style.setProperty('--side-w', `${layout.side}px`);
	if (layout.lower) proof.style.setProperty('--lower-h', `${layout.lower}px`);
	page.classList.toggle('guide-collapsed', !!layout.guideCollapsed);
	page.classList.toggle('inv-collapsed', !!layout.invCollapsed);
	function collapse(which, on) {
		page.classList.toggle(`${which}-collapsed`, on);
		setSetting('layout', { ...(settings.layout ?? {}), [`${which}Collapsed`]: on });
		(on ? (which === 'guide' ? guideRail : invRail) : page.querySelector(which === 'guide' ? '.guide-collapse' : '.pane-inv .collapse-btn'))?.focus();
	}
	dragger(split1, 'x', (x) => {
		const r = page.getBoundingClientRect();
		const w = Math.round(Math.min(Math.max(x - r.left, 220), r.width * 0.4));
		page.style.setProperty('--guide-w', `${w}px`);
		return { guide: w };
	});
	dragger(split2, 'x', (x) => {
		const r = page.getBoundingClientRect();
		const w = Math.round(Math.min(Math.max(r.right - x, 260), r.width * 0.45));
		page.style.setProperty('--side-w', `${w}px`);
		return { side: w };
	});
	dragger(splitGoals, 'y', (y) => {
		const r = proof.getBoundingClientRect();
		const hgt = Math.round(Math.min(Math.max(r.bottom - y, 100), r.height - 220));
		proof.style.setProperty('--lower-h', `${hgt}px`);
		return { lower: hgt };
	});

	const inventory = createInventory(invPane, { onToggle: () => collapse('inv', true) });

	// ---- state ------------------------------------------------------------------------------------
	let level = null;
	let mode = settings.mode === 'typewriter' ? 'typewriter' : 'editor';
	let editor = null;
	let doc = null; // levelDocument() of what Lean has (or is getting)
	let parsed = null;
	let verdict = null;
	let seq = 0; // bumps on every level load; stale async work checks it
	let steps = []; // typewriter: [{ text, status }]
	let stepGoals = []; // typewriter: goals after step i (0 = initial)
	let cursor = { line: 0, col: 0 }; // editor cursor, proof coordinates
	let solvedShown = false;
	let checking = false;

	const tw = createTypewriter(twHost, {
		onSubmit: submitStep,
		onUndo: () => {
			steps = steps.slice(0, -1);
			commitSteps();
		},
		onEditFrom: (i) => {
			const text = steps[i - 1].text;
			steps = steps.slice(0, i - 1);
			commitSteps();
			tw.setInput(text);
		},
		onSelect: () => {
			showStepGoals();
			renderHints();
		}
	});

	// ---- loading a level --------------------------------------------------------------------------
	async function load(id) {
		const my = ++seq;
		level = game.levels.get(id) ?? null;
		solvedShown = false;
		parsed = null;
		verdict = null;
		stepGoals = [];
		if (!level) {
			setCrumbs([{ label: t('map.title'), href: href.map() }]);
			clear(guideBody);
			clear(statement, h('p', t('level.notFound', { id })));
			return;
		}
		const w = level.worldObj;
		document.title = `${level.title} · ${w.title} · ${t('app.title')}`;
		setLast(level.id);
		setCrumbs([
			{ label: t('map.title'), href: href.map() },
			{ label: w.title, href: href.world(w.id) },
			{ label: `${level.index}. ${level.title}` }
		]);
		renderPageTools();
		renderGuide();
		renderStatement();
		renderModeSeg();
		inventory.setLevel(level);
		renderNotices();
		success.hidden = true;
		clear(messages);
		clear(goalsBody, h('p.muted.goals-empty', t('goals.loading')));
		goalsTitle.textContent = '';
		page.classList.toggle('is-solved', isSolved(level.id));
		drawer.hidden = true;

		const proofText = levelProgress(level.id)?.proof ?? '';
		if (mode === 'editor') {
			twHost.hidden = true;
			editorHost.hidden = false;
			await ensureEditor(proofText);
			if (my !== seq) return;
			editor.setDoc(proofText);
			caretToEnd(proofText);
		} else {
			editorHost.hidden = true;
			twHost.hidden = false;
			steps = splitSteps(proofText).map((text) => ({ text, status: 'ok' }));
			tw.setSteps(steps);
			tw.setSolved(false);
			tw.hideError();
		}
		await recheck(my);
		// Warm the cache for the worlds that come next.
		if (level.index >= w.levels.length - 2) for (const c of childWorlds(w)) if (c) prefetch(worldImports(c));
	}

	async function ensureEditor(text) {
		if (editor) return;
		const { createEditor } = await loadEditor();
		if (editor) return;
		clear(editorHost);
		editor = createEditor(editorHost, {
			doc: text,
			vim: settings.vim,
			placeholder: t('tw.placeholder'),
			label: t('level.proof'),
			onChange: onEditorChange,
			onCursor: (line, col) => {
				cursor = { line, col };
				scheduleCursor();
			},
			hover: async (line, col) => {
				if (!doc) return null;
				const res = await hoverAt(toDoc(line, col));
				const value = res?.contents?.value ?? (typeof res?.contents === 'string' ? res.contents : null);
				if (!value) return null;
				const r = res.range;
				return { value, from: r && fromDoc(r.start), to: r && fromDoc(r.end) };
			},
			renderHover: (md) => renderMarkdown(md),
			onRun: () => {}
		});
	}

	/** Puts the editor caret (and the goal view) at the end of the proof's last line with text. */
	function caretToEnd(text) {
		const ls = text.split('\n');
		let l = ls.length - 1;
		while (l > 0 && !ls[l].trim()) l--;
		cursor = { line: l, col: (ls[l] ?? '').length };
		editor?.place(cursor.line, cursor.col);
	}

	// Proof coordinates (editor) <-> document coordinates (Lean).
	// The document drops trailing whitespace (and blank lines' indentation), so a column past the end
	// of the line is clamped to it: otherwise Lean answers for the next line, or for nothing.
	const toDoc = (line, col) => {
		const docLine = doc.text.split('\n')[doc.proofLine + line] ?? '';
		return { line: doc.proofLine + line, character: Math.min(doc.indent + col, docLine.length) };
	};
	const lineIndent = (s) => s.length - s.trimStart().length;
	const contentCol = (s) => s.length - s.replace(/^[\s·]+/, '').length;
	const fromDoc = (p) => ({ line: p.line - doc.proofLine, col: Math.max(0, p.character - doc.indent) });
	const inProof = (range) => range.end.line >= doc.proofLine - 1;

	const currentProof = () => (mode === 'editor' ? (editor?.text ?? '') : joinSteps(steps.map((s) => s.text)));
	const buildDoc = (proofText) => levelDocument(level, proofText, { rules: settings.rules });

	/** Sends the current proof to Lean (whole document) and applies the result. */
	async function recheck(my = seq) {
		const d = buildDoc(currentProof());
		doc = d;
		setChecking(true);
		await showOverlayIfRestart(my);
		let r;
		try {
			r = await check(d.text);
		} catch (e) {
			setStatus(e.message, 'error');
			return;
		}
		if (my !== seq || !r.current || doc !== d) return;
		await apply(r.diagnostics, my);
	}

	async function showOverlayIfRestart(my) {
		const imports = levelImports(level);
		if (!needsRestart(imports)) return;
		const info = await packInfo(imports);
		if (my !== seq) return;
		overlayNote = info?.missingBytes > 1e6 ? t('lean.packs', { mb: Math.round(info.missingBytes / 1e6) }) : '';
		renderOverlay();
	}

	// Editor typing: held by the runtime while Lean is busy, so no debounce is needed here.
	function onEditorChange(text) {
		if (!level) return;
		saveProof(level.id, text);
		const d = buildDoc(text);
		doc = d;
		page.classList.add('stale');
		setChecking(true);
		const v = edit(d.text);
		const my = seq;
		processed(v)?.then((r) => {
			if (my !== seq || doc !== d || leanText() !== d.text) return;
			apply(r.diagnostics, my);
		});
	}


	// Where a message belongs in the editor. Lean puts the theorem's "unsolved goals" and "uses
	// sorry" on its `by` (above the editor), and end-of-input errors past the last line (the
	// document has no trailing whitespace): those go to the end of the last line with text.
	let errorLines = new Set(); // editor lines with an error (not "unsolved goals")
	const isTopUnsolved = (m) => m.unsolved && m.range.start.line < doc.proofLine;
	function editorRange(m) {
		const lines = (editor?.text ?? currentProof()).split('\n');
		let last = lines.length - 1;
		while (last > 0 && !lines[last].trim()) last--;
		const endOfText = { line: last, col: (lines[last] ?? '').length };
		const a = fromDoc(m.range.start);
		const b = fromDoc(m.range.end);
		if (m.range.start.line < doc.proofLine || a.line > last) {
			const col0 = m.range.start.line < doc.proofLine ? lineIndentOf(lines[last] ?? '') : Math.max(0, endOfText.col - 1);
			return { line0: last, col0, line1: last, col1: endOfText.col };
		}
		if (b.line > last) return { line0: a.line, col0: a.col, line1: last, col1: endOfText.col };
		return { line0: a.line, col0: a.col, line1: b.line, col1: b.col };
	}
	const lineIndentOf = (s) => s.length - s.trimStart().length;

	// Drops follow-on noise: "no goals to be solved" after an earlier error, and other errors on the
	// range of a rule message ("`simp` is not available" is the one that explains it).
	function cleanMessages(list) {
		const firstError = list.find((m) => m.severity === 'error' && !m.unsolved);
		const ruleRanges = new Set(list.filter((m) => m.rule).map((m) => JSON.stringify(m.range)));
		return list.filter((m) => {
			if (/^no goals to be solved/i.test(m.message) && firstError && firstError !== m) return false;
			if (!m.rule && ruleRanges.has(JSON.stringify(m.range)) && m.severity === 'error') return false;
			return true;
		});
	}

	// Lean can report "file done" a moment before the version's diagnostics arrive: re-apply them
	// when they do.
	let appliedVersion = -1;
	let lateHooked = false;
	function hookLateDiagnostics() {
		if (lateHooked) return;
		lateHooked = onDiagnostics((diags, v) => {
			if (v === appliedVersion && !checking && doc && leanText() === doc.text) apply(diags, seq);
		});
	}

	async function apply(diags, my) {
		hookLateDiagnostics();
		if (doc && leanText() === doc.text) appliedVersion = leanVersion();
		parsed = parseDiagnostics(diags);
		verdict = judge(parsed, inProof, { gamekit: !plainMode });
		page.classList.remove('stale');
		setChecking(false);
		if (mode === 'editor') {
			// The theorem's own "unsolved goals" (Lean puts it on `by`) only says the proof isn't finished:
			// the goal panel shows what is left and the status counts it, so it marks no line.
			const visible = cleanMessages(parsed.messages.filter((m) => (inProof(m.range) || m.severity === 'error') && !isTopUnsolved(m)));
			editor?.setDiagnostics(
				visible
					.filter((m) => !(doc.empty && (m.unsolved || m.sorry)))
					.map((m) => {
						const r = editorRange(m);
						return { line0: r.line0, col0: r.col0, line1: r.line1, col1: r.col1, severity: m.severity, message: m.message };
					})
			);
			errorLines = new Set(visible.filter((m) => m.severity === 'error' && !m.unsolved).flatMap((m) => {
				const r = editorRange(m);
				return Array.from({ length: r.line1 - r.line0 + 1 }, (_, i) => r.line0 + i);
			}));
			renderMessages(visible);
			updateCursor();
		} else {
			// Step statuses from the messages inside each step.
			const ranges = stepRanges();
			steps = steps.map((s, i) => {
				const ms = parsed.messages.filter((m) => (!m.unsolved || m.range.start.line >= ranges[i].start.line) && overlaps(m.range, ranges[i]));
				return { ...s, status: ms.some((m) => m.severity === 'error') ? 'error' : ms.some((m) => m.severity === 'warning') ? 'warning' : 'ok', messages: ms };
			});
			tw.setSteps(steps, tw.selected > steps.length || tw.selected === steps.length - 1 ? steps.length : tw.selected);
			await loadStepGoals(my);
			if (my !== seq) return;
			showStepGoals();
			renderHints();
			const outside = parsed.messages.filter((m) => m.severity === 'error' && !m.unsolved && !ranges.some((r) => overlaps(m.range, r)));
			renderMessages(outside);
		}
		onVerdict();
	}

	function onVerdict() {
		const v = verdict;
		const errors = parsed.messages.filter((m) => m.severity === 'error' && !(m.unsolved && (mode === 'typewriter' || doc.empty)) && !isTopUnsolved(m)).length;
		const top = parsed.messages.find(isTopUnsolved);
		const left = top && !doc.empty ? goalsFromUnsolved(top.message).length : 0;
		if (v === 'solved') setStatus(t('goals.solved'), 'ok');
		else if (v === 'ruleBroken') setStatus(t('level.solved'), 'warn');
		else if (errors) setStatus(`${errors} ${errors === 1 ? 'error' : 'errors'}`, 'error');
		else if (left) setStatus(t(left === 1 ? 'level.goalLeft' : 'level.goalsLeft', { n: left }), '');
		else if (!doc.empty && parsed.messages.some((m) => m.sorry && inProof(m.range))) setStatus(t('level.unfinished'), 'warn');
		else setStatus('', '');
		const wasRecheck = needsRecheck(level.id);
		if (v === 'solved') {
			markSolved(level.id, level.hash);
			page.classList.add('is-solved');
			if (wasRecheck) renderNotices();
			showSuccess();
		} else {
			if (wasRecheck && !currentEdited) {
				markUnsolved(level.id);
				renderNotices(true);
			}
			success.hidden = v !== 'ruleBroken';
			if (v === 'ruleBroken') clear(success, h('p.notice.notice-warn', icon('alert', 16), t('level.relaxedUnsolved')));
			tw.setSolved(false);
			solvedShown = false;
			renderGuideConclusion(false);
		}
		currentEdited = false;
	}
	let currentEdited = false;

	function showSuccess() {
		const next = nextLevel(level);
		const w = level.worldObj;
		const nextWorlds = next ? [] : childWorlds(w).filter(Boolean);
		const nextBtn = next
			? h('a.btn.primary', { href: href.level(next.id) }, t('level.next'), icon('arrowRight', 16))
			: nextWorlds[0]
				? h('a.btn.primary', { href: href.world(nextWorlds[0].id) }, t('level.nextWorld', { world: nextWorlds[0].title }), icon('arrowRight', 16))
				: h('a.btn.primary', { href: href.map() }, t('level.backToMap'), icon('map', 16));
		clear(
			success,
			h('div.success-head', h('span.success-icon', icon('check', 20)), h('div', h('h3', t('level.solved')), h('p.muted', `${w.title} · ${t('level.of', { n: level.index, total: w.levels.length })}`))),
			level.conclusion ? h('div.success-conclusion', renderMarkdown(level.conclusion)) : null,
			h('div.success-actions', next ? h('a.btn', { href: href.world(w.id) }, icon('map', 16), w.title) : null, nextBtn)
		);
		success.hidden = false;
		tw.setSolved(true);
		renderGuideConclusion(true);
		if (!solvedShown) {
			solvedShown = true;
			success.classList.remove('pop');
			void success.offsetWidth;
			success.classList.add('pop');
			if (mode === 'typewriter') nextBtn.focus({ preventScroll: true });
			success.scrollIntoView({ block: 'nearest', behavior: document.documentElement.classList.contains('reduce-motion') ? 'auto' : 'smooth' });
		}
	}

	// ---- typewriter ---------------------------------------------------------------------------------
	function stepRanges(list = steps) {
		const out = [];
		let line = doc.proofLine;
		for (const s of list) {
			const n = s.text.split('\n').length;
			const last = s.text.split('\n').at(-1);
			out.push({ start: { line, character: 0 }, end: { line: line + n - 1, character: doc.indent + last.length }, firstLine: line });
			line += n;
		}
		return out;
	}
	const overlaps = (r, s) => !(cmp(r.end, s.start) < 0 || cmp(r.start, s.end) > 0);

	// Where to ask for the goals after step i: the start of the next step (its goals before it,
	// which is the outer goal even after a multi-line step), or the end of the last one.
	function stepGoalPos(i, ranges) {
		if (i === 0) return { line: doc.proofLine, character: doc.indent };
		if (i < ranges.length) return { line: ranges[i].firstLine, character: doc.indent };
		return ranges[i - 1].end;
	}

	async function loadStepGoals(my) {
		const ranges = stepRanges();
		const want = [];
		for (let i = 0; i <= steps.length; i++) want.push(goalsAt(stepGoalPos(i, ranges)));
		const got = await Promise.all(want);
		if (my !== seq) return;
		stepGoals = got;
		// After the last step Lean is asked inside it (a bullet or nested `by` answers "no goals" there):
		// the goals still open are those of the theorem's "unsolved goals" error; none once solved.
		if (verdict === 'solved' && steps.length) stepGoals[steps.length] = { goals: [] };
		else if (steps.length) {
			const top = parsed?.messages.find((m) => m.unsolved && m.range.start.line < doc.proofLine);
			if (top) stepGoals[steps.length] = { goals: goalsFromUnsolved(top.message) };
		}
	}

	function showStepGoals() {
		const i = tw.selected;
		goalsTitle.textContent = i === 0 ? t('tw.initial') : t('tw.goalsAfter', { n: i });
		const g = stepGoals[i];
		const prev = i > 0 ? stepGoals[i - 1]?.goals : null;
		const closed = !!(prev && g?.goals?.length && g.goals.length < prev.length && steps[i - 1]?.status !== 'error');
		clear(goalsBody, renderGoals(g ?? null, { empty: t('goals.loading'), closed, solvedText: verdict === 'solved' ? t('goals.solved') : t('goals.none') }));
	}

	async function submitStep(text) {
		if (!level) return { ok: false };
		const my = seq;
		const cand = [...steps, { text, status: 'ok' }];
		const d = buildDoc(joinSteps(cand.map((s) => s.text)));
		setChecking(true);
		let r;
		try {
			r = await check(d.text);
		} catch (e) {
			setChecking(false);
			return { ok: false, messages: [{ severity: 'error', message: e.message }] };
		}
		if (my !== seq) return { ok: false };
		const p = parseDiagnostics(r.diagnostics);
		const prevDoc = doc;
		doc = d;
		const range = stepRanges(cand).at(-1);
		// Errors from the new step; "unsolved goals" counts when it is inside the step (a bullet or
		// `have … := by` left unfinished), not the theorem's own (the proof just isn't done yet).
		const errs = p.messages.filter((m) => m.severity === 'error' && cmp(m.range.end, range.start) >= 0 && (!m.unsolved || m.range.start.line >= range.start.line));
		if (errs.length) {
			// A block left unfinished: say what to do rather than show Lean's goal dump.
			for (const m of errs) if (m.unsolved) m.message = t('tw.unfinished');
			doc = prevDoc;
			setChecking(false);
			setStatus(lastStatus[0], lastStatus[1]);
			return { ok: false, messages: errs };
		}
		steps = cand;
		saveProof(level.id, joinSteps(steps.map((s) => s.text)));
		tw.setSteps(steps, steps.length);
		await apply(r.diagnostics, my);
		return { ok: true };
	}

	function commitSteps() {
		saveProof(level.id, joinSteps(steps.map((s) => s.text)));
		tw.hideError();
		tw.setSteps(steps, steps.length);
		recheck();
	}

	// ---- editor cursor: goals and hints ------------------------------------------------------------
	let cursorSeq = 0;
	const scheduleCursor = debounce(() => updateCursor(), 40);
	async function updateCursor() {
		if (mode !== 'editor' || !doc) return;
		const my = ++cursorSeq;
		goalsTitle.textContent = `${t('msg.line', { n: cursor.line + 1 })}`;
		renderHints();
		renderMessages();
		// Lean doesn't have the current text yet: its goals would be for the old one.
		if (checking) {
			goalsBody.classList.add('dim');
			return;
		}
		goalsBody.classList.remove('dim');
		const r = await cursorGoals(cursor.line, cursor.col);
		if (my !== cursorSeq) return;
		const done = r.goals && !r.goals.length;
		const solved = done && verdict === 'solved' && !r.remaining?.length && r.last;
		clear(
			goalsBody,
			renderGoals(r.goals ? { goals: r.goals } : null, {
				solvedText: solved ? t('goals.solved') : r.remaining?.length ? t('goals.caseDone') : r.stepDone && !(verdict === 'solved' && r.last) ? t('goals.stepDone') : t('goals.none'),
				note: r.missing?.length ? t('goals.missingArms', { cases: r.missing.map((c) => '`' + c + '`').join(', ') }) : null,
				remaining: done ? r.remaining : null,
				closed: r.closed,
				empty: t('goals.none')
			})
		);
	}

	// The goals to show for the editor cursor. Lean answers for the exact position; where its answer
	// is empty or no help to a player, look nearby: a blank line shows the state after the line above
	// it, an empty bullet `·` shows the goal it is about to prove, and where a case has just been
	// closed (Lean answers "no goals") the goals still open around it are listed.
	// Returns { goals: string[] | null, remaining: string[] | null, last: no proof line follows }.
	async function cursorGoals(line, col) {
		const lines = (editor?.text ?? '').split('\n');
		const text = (l) => lines[l] ?? '';
		let L = Math.min(line, lines.length - 1);
		let C = col;
		if (!text(L).trim()) {
			let k = L - 1;
			while (k >= 0 && !text(k).trim()) k--;
			if (k >= 0) [L, C] = [k, text(k).length];
			else C = 0;
		}
		const nextLine = (from, maxIndent) => {
			for (let j = from + 1; j < lines.length; j++) if (text(j).trim() && lineIndent(text(j)) <= maxIndent) return j;
			return -1;
		};
		const last = nextLine(L, Infinity) < 0;
		if (errorLines.has(L) && text(L).trim()) {
			// The line's tactic failed (or is half typed): Lean's answer after it is error recovery
			// ("no goals", or the wrong case). Show the goals it was meant to work on.
			const before = await goalsAt(toDoc(L, contentCol(text(L))));
			return { goals: Array.isArray(before?.goals) ? before.goals : null, remaining: null, last, failed: true };
		}
		const g = await goalsAt(toDoc(L, C));
		const goals = Array.isArray(g?.goals) ? g.goals : null;
		const atBullet = /^\s*·\s*$/.test(text(L)) && C >= text(L).indexOf('·') + 1;
		if (atBullet) {
			// Lean's answer inside an empty bullet is from after the failed bullet (the next case, or none).
			const before = await goalsAt(toDoc(L, text(L).indexOf('·')));
			if (before?.goals?.length) return { goals: [before.goals[0]], remaining: null, last };
		}
		if (!goals || !text(L).trim()) return { goals, remaining: null, last };
		if (goals.length) {
			// The line's tactic closed a goal and others are left (e.g. `exact hp` after `constructor`).
			const start = contentCol(text(L));
			const before = C > start ? await goalsAt(toDoc(L, start)) : null;
			return { goals, remaining: null, last, closed: (before?.goals?.length ?? 0) > goals.length };
		}
		// No goals here: which are still open after the enclosing block (bullet, `have … := by`, …)?
		let j = nextLine(L, contentCol(text(L)) - 1);
		// A one-line `have h : T := by tac`: its inner goal is done; the next line at the same depth
		// shows what is left.
		if (j < 0 && /:=\s*by\b/.test(text(L))) j = nextLine(L, lineIndent(text(L)));
		if (j >= 0) {
			const after = await goalsAt(toDoc(j, lineIndent(text(j))));
			if (after?.goals?.length) return { goals, remaining: after.goals, last };
		}
		// Nothing follows: the theorem's own "unsolved goals" error lists what is left.
		const top = parsed?.messages.find((m) => m.unsolved && m.range.start.line < doc.proofLine);
		if (top && last) return { goals, remaining: goalsFromUnsolved(top.message), last };
		// A `calc` step's proof, or an arm with others still to write: this part is done.
		const missing = [...new Set((parsed?.messages ?? []).flatMap((m) => [...m.message.matchAll(/Alternative `([^`]+)` has not been provided/g)].map((x) => x[1])))];
		return { goals, remaining: null, last, stepDone: true, missing };
	}

	// ---- hints --------------------------------------------------------------------------------------
	function currentHints() {
		if (!parsed || !doc) return null;
		if (mode === 'typewriter') {
			const i = tw.selected;
			if (i === 0) return hintsAt(parsed.hints, { line: doc.proofLine - 1, character: 1e6 });
			// Where the step's goals come from (see stepGoalPos): after a step that ends a bullet,
			// the start of the next step shows the goal after the bullet, its end shows none.
			const ranges = stepRanges();
			if (i > ranges.length) return null;
			// After the last step: the hints reported on the line after the proof.
			const pos = i === ranges.length && i > 0 ? { line: ranges[i - 1].end.line + 1, character: 1e6 } : stepGoalPos(i, ranges);
			return hintsAt(parsed.hints, pos);
		}
		const lines = (editor?.text ?? '').split('\n');
		let line = cursor.line;
		let col = errorLines.has(line) ? contentCol(lines[line] ?? '') : cursor.col;
		// An arm header (`| succ k ih =>`) has no step of its own: use its first tactic's hints.
		if (/^\s*\|.*=>\s*$/.test(lines[line] ?? '') && (lines[line + 1] ?? '').trim()) [line, col] = [line + 1, contentCol(lines[line + 1])];
		return hintsAt(parsed.hints, toDoc(line, col)) ?? hintsAt(parsed.hints, { line: doc.proofLine - 1, character: 1e6 });
	}

	const hintsBox = h('section.hints', { 'aria-label': t('level.hints'), 'aria-live': 'polite' });
	function renderHints() {
		if (!level) return;
		const entry = currentHints();
		// GameKit reports every reference hint whose goal matches, earliest first; the step the player
		// is on is the last group (a visible hint and the hidden ones after it).
		const all = entry?.hints ?? [];
		const start = all.findLastIndex((x) => !x.hidden);
		const list = start > 0 ? all.slice(start) : all;
		// Nothing is shown until asked for: each click reveals the next hint at this step, in
		// source order (the nudge first, the explicit tactic last).
		const key = list[0]?.text ?? '';
		const shown = Math.min(list.length, hintsRevealed(level.id, key));
		const items = list.slice(0, shown);
		const left = list.length - shown;
		clear(
			hintsBox,
			h('h2.section-title', icon('bulb', 16), t('level.hints')),
			items.map((x, i) => h(`div.hint-card${i ? '.hint-hidden' : ''}`, renderMarkdown(x.text))),
			!parsed
				? h('p.muted.small', t('level.waiting'))
				: !list.length
					? h('p.muted.small', t('level.noHints'))
					: left
						? h(
								'button.btn.btn-sm.more-help',
								{ type: 'button', on: { click: () => (revealHint(level.id, key, shown + 1), renderHints()) } },
								icon('bulb', 14),
								shown ? t('level.moreHelpLeft', { n: left }) : t('level.firstHint')
							)
						: null
		);
	}

	// ---- rendering pieces -----------------------------------------------------------------------------
	const conclusionBox = h('section.conclusion', { hidden: true });
	function renderGuide() {
		const w = level.worldObj;
		clear(
			guideBody,
			h('p.eyebrow', `${w.title} · ${t('level.of', { n: level.index, total: w.levels.length })}`),
			h('h1.level-title', level.title, level.boss ? h('span.tag.tag-boss', t('world.boss')) : null),
			level.intro ? h('div.intro', renderMarkdown(level.intro)) : null,
			hintsBox,
			conclusionBox
		);
		renderHints();
		renderGuideConclusion(false);
	}
	function renderGuideConclusion(show) {
		conclusionBox.hidden = !show || !level.conclusion;
		if (show && level.conclusion) clear(conclusionBox, h('h2.section-title', icon('sparkle', 16), t('level.conclusion')), renderMarkdown(level.conclusion));
	}

	function renderStatement() {
		clear(
			statement,
			h(
				'div.statement-head',
				h('span.eyebrow', t('level.statement')),
				isSolved(level.id) ? h('span.done-chip', icon('check', 12), t('level.solvedBefore')) : null
			),
			level.description ? h('div.statement-text', renderMarkdown(level.description)) : null,
			h('pre.code.statement-code', h('code', highlightLean(`theorem ${level.name} ${level.signature} := by`)))
		);
	}

	function renderModeSeg() {
		clear(
			modeSeg,
			['editor', 'typewriter'].map((m) =>
				h(
					'label',
					h('input', { type: 'radio', name: 'proof-mode', value: m, checked: mode === m, on: { change: () => switchMode(m) } }),
					icon(m === 'editor' ? 'edit' : 'type', 14),
					h('span', t(`level.mode.${m}`))
				)
			)
		);
	}

	async function switchMode(m) {
		if (m === mode) return;
		const text = currentProof();
		mode = m;
		setSetting('mode', m);
		renderModeSeg();
		if (m === 'editor') {
			twHost.hidden = true;
			editorHost.hidden = false;
			await ensureEditor(text);
			editor.setDoc(text);
			caretToEnd(text);
			editor.focus();
		} else {
			editorHost.hidden = true;
			twHost.hidden = false;
			steps = splitSteps(text).map((s) => ({ text: s, status: 'ok' }));
			tw.setSteps(steps);
			tw.focus();
		}
		clear(messages);
		recheck();
	}

	// Messages, lean.nvim style: in the editor only those on the cursor's line are shown in full
	// (the editor underlines the rest); the others are listed as links to their lines. "unsolved
	// goals" errors are never shown in full: the goal panel shows those goals.
	let shownMessages = [];
	function renderMessages(list = shownMessages) {
		shownMessages = list;
		const all = list.filter((m) => !m.sorry || mode === 'editor').filter((m) => !((m.unsolved || m.sorry) && doc.empty));
		const lineOf = (m) => (mode === 'editor' ? editorRange(m).line0 : m.range.start.line >= doc.proofLine ? fromDoc(m.range.start).line : null);
		const here = (m) => {
			if (mode !== 'editor') return !m.unsolved;
			if (m.unsolved) return false;
			const r = editorRange(m);
			return r.line0 <= cursor.line && cursor.line <= r.line1;
		};
		const full = all.filter(here);
		const elsewhere = all.filter((m) => !here(m));
		if (!full.length && !elsewhere.length) {
			clear(messages);
			return;
		}
		const jump = (m) => {
			const r = editorRange(m);
			editor?.goto(r.line0, r.col0);
		};
		clear(
			messages,
			full.length
				? h(
						'ul.msg-list',
						full.map((m) =>
							h(
								`li.msg.msg-${m.severity}`,
								h('div.msg-head', h('span.msg-dot'), h('span.msg-sev', t(`msg.${m.severity}`)), lineOf(m) !== null ? h('span.msg-loc', t('msg.line', { n: lineOf(m) + 1 })) : null),
								leanMessage(m.message)
							)
						)
					)
				: null,
			elsewhere.length
				? h(
						'div.msg-elsewhere',
						h('span.muted', t(full.length ? 'msg.alsoAt' : 'msg.at')),
						elsewhere.map((m) =>
							h(
								`button.msg-chip.msg-${m.severity}`,
								{ type: 'button', title: m.message.split('\n')[0], on: { click: () => jump(m) } },
								h('span.msg-dot'),
								m.unsolved ? t('msg.unsolved') : t(`msg.${m.severity}`),
								lineOf(m) !== null ? ` · ${t('msg.line', { n: lineOf(m) + 1 })}` : ''
							)
						)
					)
				: null
		);
	}

	function renderNotices(recheckFailed = false) {
		const w = level.worldObj;
		const parts = [];
		if (!worldRecommended(w) && !progress.worlds[w.id]?.goAhead) {
			parts.push(
				h(
					'div.notice-card',
					{ role: 'note' },
					h('div.notice-text', h('strong', t('world.aheadTitle')), h('p', t('world.aheadBody', { world: w.title, worlds: worldNames(missingPrereqs(w)) }))),
					h(
						'div.notice-actions',
						h('a.btn.btn-sm', { href: href.world(missingPrereqs(w)[0]?.id ?? w.id) }, t('world.aheadBack')),
						h(
							'button.btn.btn-sm.primary',
							{
								type: 'button',
								on: {
									click: () => {
										setWorldGoAhead(w.id);
										renderNotices();
									}
								}
							},
							t('world.aheadGo')
						)
					)
				)
			);
		}
		if (needsRecheck(level.id)) parts.push(h('p.notice', icon('refresh', 14), t('level.recheck')));
		else if (recheckFailed) parts.push(h('p.notice.notice-warn', icon('alert', 14), t('level.recheckFailed')));
		clear(notices, ...parts);
	}

	function renderPageTools() {
		const prev = prevLevel(level);
		const next = nextLevel(level);
		setPageTools(
			h(
				'div.level-nav',
				prev
					? h('a.icon', { href: href.level(prev.id), title: `${t('nav.prev')} (Alt+←)`, 'aria-label': t('nav.prev') }, icon('left', 20))
					: h('span.icon.disabled', { 'aria-hidden': 'true' }, icon('left', 20)),
				h(
					'button.btn.btn-sm.levels-btn',
					{ type: 'button', 'aria-haspopup': 'dialog', on: { click: toggleDrawer } },
					icon('list', 16),
					h('span', `${level.index} / ${level.worldObj.levels.length}`)
				),
				next
					? h('a.icon', { href: href.level(next.id), title: `${t('nav.next')} (Alt+→)`, 'aria-label': t('nav.next') }, icon('right', 20))
					: h('span.icon.disabled', { 'aria-hidden': 'true' }, icon('right', 20))
			)
		);
	}

	function toggleDrawer() {
		if (!drawer.hidden) return closeDrawer();
		const w = level.worldObj;
		clear(
			drawer,
			h('div.drawer-backdrop', { on: { click: closeDrawer } }),
			h(
				'div.drawer-panel',
				{ role: 'dialog', 'aria-label': t('nav.levels') },
				h('div.drawer-head', h('h2', w.title), h('button.icon', { type: 'button', 'aria-label': t('settings.close'), on: { click: closeDrawer } }, icon('x'))),
				levelList(w, level),
				h('a.btn.btn-sm.drawer-map', { href: href.world(w.id) }, icon('map', 14), t('nav.map'))
			)
		);
		drawer.hidden = false;
		drawer.querySelector('.current')?.focus();
		drawer.addEventListener('click', (e) => e.target.closest('a') && closeDrawer(), { once: true });
	}
	function closeDrawer() {
		drawer.hidden = true;
	}

	resetBtn.addEventListener('click', async () => {
		if (!level || !currentProof().trim()) return;
		if (!(await confirm({ title: t('level.reset'), body: t('level.resetConfirm'), ok: t('level.reset'), danger: true }))) return;
		saveProof(level.id, '');
		currentEdited = true;
		if (mode === 'editor') editor.setDoc('');
		else {
			steps = [];
			tw.setSteps(steps);
			tw.hideError();
		}
		recheck();
	});

	// ---- status / overlay -----------------------------------------------------------------------------
	let lastStatus = ['', ''];
	function setStatus(text, kind) {
		if (kind !== 'busy') lastStatus = [text, kind];
		statusEl.textContent = text;
		statusEl.dataset.kind = kind;
	}
	function setChecking(b) {
		checking = b;
		if (b) setStatus(t('lean.checking'), 'busy');
	}

	let overlayNote = '';
	let leanPhase = null;
	function renderOverlay() {
		const s = leanPhase;
		if (!s) return;
		const show = s.phase !== 'ready' && s.phase !== 'idle';
		overlay.hidden = !show;
		if (!show) {
			overlayNote = '';
			return;
		}
		const pct = s.total ? Math.round((100 * s.got) / s.total) : 0;
		const mb = (n) => (n / 1e6).toFixed(0);
		const failed = s.phase === 'error' || s.phase === 'unsupported';
		clear(
			overlay,
			h(
				'div.overlay-card',
				failed ? icon('alert', 22) : h('span.spinner', { 'aria-hidden': 'true' }),
				h(
					'p',
					failed
						? s.phase === 'unsupported'
							? t('lean.unsupported', { what: s.error })
							: `${t('lean.error')}: ${s.error ?? ''}`
						: s.phase === 'restarting'
							? t('lean.loadingWorld')
							: s.phase === 'starting' || !s.total
								? t('lean.starting')
								: t('lean.downloading', { what: s.label || 'Lean' })
				),
				!failed && s.total ? h('div.progress', { role: 'progressbar', 'aria-valuenow': pct, 'aria-valuemin': 0, 'aria-valuemax': 100 }, h('span', { style: { width: `${pct}%` } })) : null,
				!failed && s.total ? h('p.muted.small', t('lean.progress', { got: mb(s.got), total: mb(s.total) })) : null,
				overlayNote ? h('p.muted.small', overlayNote) : null
			)
		);
	}
	const unsubStatus = onStatus((s) => {
		leanPhase = s;
		renderOverlay();
	});

	// ---- keys and settings ------------------------------------------------------------------------------
	function onKey(e) {
		if (e.altKey && !e.ctrlKey && !e.metaKey && (e.key === 'ArrowLeft' || e.key === 'ArrowRight') && level) {
			const target = e.key === 'ArrowLeft' ? prevLevel(level) : nextLevel(level);
			if (target) {
				e.preventDefault();
				go(href.level(target.id));
			}
			return;
		}
		if (e.key === 'Escape' && !drawer.hidden) {
			closeDrawer();
			return;
		}
		const typing = e.target.closest?.('input, textarea, select, .cm-editor');
		if (e.key === '/' && !typing && !e.ctrlKey && !e.metaKey) {
			e.preventDefault();
			if (matchMedia('(max-width: 900px)').matches) setTab('inventory');
			inventory.focusSearch();
		}
	}
	addEventListener('keydown', onKey);
	const unsubSettings = onStore('settings', ({ name, value }) => {
		if (!level) return;
		if (name === 'vim') editor?.setVim(value);
		else if (name === 'rules') (recheck(), inventory.refresh());
		else if (name === 'showLocked') inventory.refresh();
		else if (name === 'mode' && value !== mode) switchMode(value);
	});
	const unsubProgress = onStore('progress', () => {
		if (!level) return;
		inventory.refresh();
		renderStatement();
	});

	load(firstId);

	return {
		load,
		refresh: () => level && (renderNotices(), inventory.refresh()),
		destroy() {
			seq++;
			removeEventListener('keydown', onKey);
			unsubStatus();
			unsubSettings();
			unsubProgress();
			editor?.destroy();
			editor = null;
		}
	};
}

function dragger(handle, axis, onMove) {
	handle.addEventListener('pointerdown', (e) => {
		e.preventDefault();
		handle.setPointerCapture(e.pointerId);
		document.body.classList.add('dragging');
		let last = null;
		const move = (ev) => (last = onMove(axis === 'x' ? ev.clientX : ev.clientY));
		const up = () => {
			handle.removeEventListener('pointermove', move);
			document.body.classList.remove('dragging');
			if (last) setSetting('layout', { ...(settings.layout ?? {}), ...last });
		};
		handle.addEventListener('pointermove', move);
		handle.addEventListener('pointerup', up, { once: true });
	});
}
