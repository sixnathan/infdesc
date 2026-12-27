// The level page: statement, proof (editor or typewriter) and goals on one quiet sheet. The text
// with the hints (left) and the tools (right) wait at the edges: hovering over an edge shows the
// panel on top of the page, a click pins it as a column. Everything else is in the header's menu. On
// narrow screens the three parts are tabs. One instance stays mounted while the player moves between levels; a level switch swaps the content and replaces Lean's document (no restart when
// the imports are the same).
import { reloadForNewVersion } from '../reload.js';
import { h, icon, clear, debounce } from '../dom.js';
import { t } from '../i18n.js';
import { settings, setSetting, progress, levelProgress, saveProof, setNotes, setRating, restoreProof, introduceSavedProofs, replacedByMerge, markSolved, markUnsolved, setLast, hintsRevealed, revealHint, setWorldGoAhead, on as onStore } from '../store.js';
import { game, inventoryStates, isSolved, needsRecheck, prevLevel, nextLevel, worldRecommended, missingPrereqs, childWorlds, worldImports } from '../game.js';
import { href, go } from '../router.js';
import { renderMarkdown, highlightLean } from '../markdown.js';
import { levelDocument, levelImports, plainMode } from '../leveldoc.js';
import { parseDiagnostics, verdict as judge, hintsAt, cmp } from '../messages.js';
import { check, edit, processed, goalsAt, hoverAt, needsRestart, packInfo, onStatus, leanText, leanVersion, onDiagnostics, diagnosticsFor, prefetch } from '../lean.js';
import { noteCheck, noteHint } from '../telemetry.js';
import { renderGoals, leanMessage, goalsFromUnsolved, goalEl, parseGoal } from './goals.js';
import { createTypewriter, splitSteps, joinSteps } from './typewriter.js';
import { createInventory } from './inventory.js';
import { createGlossary } from '../glossary.js';
import { levelList, worldNames } from './map.js';
import { isGym, isMasked, isDrawn, shownTitle, shownName, shownDescription, revealTitle, gymPrev, gymNext, draw, canDraw, isReady, missing } from '../gym.js';
import { confirm, modal, toast } from './modal.js';
import { syncState, onSync } from '../sync.js';

let editorModule = null;
const loadEditor = () => (editorModule ??= import('./editor.js').catch((e) => ((editorModule = null), reloadForNewVersion(e))));

export function mountLevel(main, firstId, { setCrumbs, setPageTools, setPageMenu }) {
	main.className = 'page-level';

	// ---- skeleton ---------------------------------------------------------------------------------
	const guideBody = h('div.guide-body');
	const guideLabel = h('span');
	const guideRail = h('button.rail', { type: 'button', title: t('panel.pin'), on: { click: () => collapse('guide', false) } }, guideLabel);
	const guide = h(
		'aside.pane.pane-guide',
		{ 'aria-label': t('level.intro'), dataset: { pane: 'text' } },
		h('button.icon.collapse-btn.guide-collapse', { type: 'button', title: t('panel.collapse'), 'aria-label': t('panel.collapse'), on: { click: () => collapse('guide', true) } }, icon('left', 16)),
		guideBody,
		guideRail
	);

	const notices = h('div.notices');
	const statement = h('section.statement', { 'aria-label': t('level.statement') });
	const statusEl = h('span.check-status', { 'aria-live': 'polite' });
	const editorHost = h('div.editor-host');
	const twHost = h('div.tw-host');
	const messages = h('div.messages', { 'aria-label': t('level.messages') });
	const success = h('div.success', { hidden: true, role: 'status' });
	const overlay = h('div.lean-overlay', { hidden: true });
	// A gym problem whose story levels are not solved yet: covers the proof with what to solve first.
	const gymLock = h('div.gym-lock', { hidden: true });
	const proofBody = h('div.proof-body', editorHost, twHost, overlay, gymLock);
	const goalsTitle = h('span.panel-sub');
	const goalsBody = h('div.goals-body');
	const goalsSection = h('section.goals-section', { 'aria-label': t('level.goals') }, h('div.panel-head', h('h2', t('level.goals')), goalsTitle, statusEl), goalsBody);
	const splitGoals = h('div.split.split-y', { role: 'separator', 'aria-orientation': 'horizontal', tabindex: -1 });
	const splitCols = h('div.split.split-x.split-cols', { role: 'separator', 'aria-orientation': 'vertical', tabindex: -1 });
	const conclusionBox = h('section.conclusion', { hidden: true });
	const lower = h('div.proof-lower', success, conclusionBox, goalsSection, messages);
	const moreBelow = () => lower.classList.toggle('more-below', lower.scrollTop + lower.clientHeight < lower.scrollHeight - 4);
	lower.addEventListener('scroll', moreBelow, { passive: true });
	new ResizeObserver(moreBelow).observe(lower);
	new MutationObserver(() => requestAnimationFrame(moreBelow)).observe(lower, { childList: true, subtree: true, characterData: true });
	const sheet = h('div.sheet', notices, statement, h('h2.sr-only', t('level.proof')), proofBody, splitGoals, splitCols, lower);
	const proof = h('section.pane.pane-proof', { dataset: { pane: 'proof' } }, sheet);

	const invRail = h('button.rail', { type: 'button', title: t('panel.pin'), on: { click: () => collapse('inv', false) } }, h('span', t('inv.title')));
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
	if (layout.lower) sheet.style.setProperty('--lower-h', `${layout.lower}px`);
	if (layout.goals) sheet.style.setProperty('--goals-w', `${layout.goals}px`);
	// Pinned or at the edge. The tools start at the edge; the text starts pinned where there is one to
	// read (a gym problem has only hints). What the player chooses is remembered, per kind of level.
	const foldKey = (which) => (which === 'inv' ? 'toolsPinned' : level?.intro ? 'textPinned' : 'hintsPinned');
	function applyFolds() {
		const l = settings.layout ?? {};
		page.classList.toggle('guide-collapsed', !(l[foldKey('guide')] ?? !!level?.intro));
		page.classList.toggle('inv-collapsed', !(l.toolsPinned ?? false));
		guideLabel.textContent = t(level?.intro ? 'level.mobile.text' : 'level.hints');
	}
	function collapse(which, on) {
		setSetting('layout', { ...(settings.layout ?? {}), [foldKey(which)]: !on });
		peek(which, false);
		applyFolds();
		(on ? (which === 'guide' ? guideRail : invRail) : page.querySelector(which === 'guide' ? '.guide-collapse' : '.pane-inv .collapse-btn'))?.focus({ preventScroll: true });
	}
	const peek = (which, on) => page.classList.toggle(`${which}-peek`, on);
	const peeking = (which) => page.classList.contains(`${which}-peek`);
	for (const [which, el, rail] of [['guide', guide, guideRail], ['inv', side, invRail]]) {
		let timer = 0;
		const later = (on, ms) => {
			clearTimeout(timer);
			// A definition card from this pane's text keeps it open while it is shown.
			timer = setTimeout(() => (on || ((!el.contains(document.activeElement) || document.activeElement === rail) && !glossary.shownFrom(el))) && peek(which, on), ms);
		};
		rail.addEventListener('pointerenter', (e) => e.pointerType === 'mouse' && later(true, 90));
		el.addEventListener('pointerenter', () => peeking(which) && clearTimeout(timer));
		el.addEventListener('pointerleave', (e) => e.pointerType === 'mouse' && later(false, 280));
		el.addEventListener('focusout', (e) => peeking(which) && !el.contains(e.relatedTarget) && !el.matches(':hover') && later(false, 0));
	}
	// While the player writes, the header and the edges step back; moving the mouse brings them back.
	const writing = (e) => !e.metaKey && !e.ctrlKey && e.key.length === 1 && document.body.classList.add('is-writing');
	const notWriting = (e) => (e.movementX || e.movementY) && document.body.classList.remove('is-writing');
	proofBody.addEventListener('keydown', writing);
	addEventListener('pointermove', notWriting, { passive: true });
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
		const r = sheet.getBoundingClientRect();
		const hgt = Math.round(Math.min(Math.max(r.bottom - y, 100), r.height - 220));
		sheet.style.setProperty('--lower-h', `${hgt}px`);
		return { lower: hgt };
	});

	dragger(splitCols, 'x', (x) => {
		const r = sheet.getBoundingClientRect();
		const w = Math.round(Math.min(Math.max(r.right - x, 280), r.width - 340));
		sheet.style.setProperty('--goals-w', `${w}px`);
		return { goals: w };
	});

	const inventory = createInventory(invPane, { onToggle: () => collapse('inv', true) });
	function showInTools(kind, name) {
		inventory.show(kind, name);
		if (matchMedia('(max-width: 900px)').matches) setTab('inventory');
		else if (page.classList.contains('inv-collapsed')) peek('inv', true);
	}

	// Level text: markdown, with the definitions the player has met marked (hover for the definition).
	const glossary = createGlossary({ open: (item) => showInTools('definitions', item.name) });
	let known = { level: null, items: [] };
	function md(text) {
		if (known.level !== level) {
			const states = inventoryStates(level).definitions;
			known = { level, items: [...game.inventory.definitions.values()].filter((d) => d.terms.length && ['unlocked', 'disabled'].includes(states.get(d.name))) };
		}
		const el = renderMarkdown(text);
		glossary.mark(el, known.items);
		return el;
	}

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
		if (w.kind === 'gym') gymHeader();
		else {
			document.title = `${level.title} · ${w.title} · ${t('app.title')}`;
			setLast(level.id);
			setCrumbs([
				{ label: t('map.title'), href: href.map() },
				{ label: w.title, href: href.world(w.id) },
				{ label: `${level.index}. ${level.title}` }
			]);
		}
		applyFolds();
		peek('guide', false);
		peek('inv', false);
		renderPageTools();
		renderGuide();
		renderStatement();
		inventory.setLevel(level);
		glossary.hide();
		renderNotices();
		success.hidden = true;
		clear(messages);
		clear(goalsBody, h('p.muted.goals-empty', t('goals.loading')));
		goalsTitle.textContent = '';
		page.classList.toggle('is-solved', isSolved(level.id));
		drawer.hidden = true;

		if (level.goalForm) introduceSavedProofs(level.id, level.goalForm);
		const proofText = levelProgress(level.id)?.proof ?? '';
		loadedProof = proofText;
		if (mode === 'editor') {
			twHost.hidden = true;
			editorHost.hidden = false;
			await ensureEditor(proofText);
			if (my !== seq) return;
			editor.setDoc(proofText);
			caretToEnd(proofText);
			// Vim keys work at once, with the block cursor in view (not on touch screens: no keyboard there).
			if (settings.vim && !matchMedia('(pointer: coarse)').matches && !document.querySelector('dialog[open]') && !document.activeElement?.closest('input, textarea')) editor.focus();
		} else {
			editorHost.hidden = true;
			twHost.hidden = false;
			steps = splitSteps(proofText).map((text) => ({ text, status: 'ok' }));
			tw.setSteps(steps);
			tw.setSolved(false);
			tw.hideError();
		}
		await recheck(my);
		// Warm the cache for the worlds that come next: at once when they need a larger library than
		// this world (the first world is kept small so that Lean starts quickly), else near the end.
		const bigger = (c) => c.imports.join() !== w.imports.join();
		for (const c of childWorlds(w)) if (c && (bigger(c) || level.index >= w.levels.length - 2)) prefetch(worldImports(c));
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
	const inProof = (range) => range.end.line >= (doc.theoremLine ?? doc.proofLine - 1);

	const currentProof = () => (mode === 'editor' ? (editor?.text ?? '') : joinSteps(steps.map((s) => s.text)));
	// A `\…` abbreviation still being typed is not Lean: blank it (same length, so columns match).
	// A `\` followed by a space is set difference (`A \ B`) and stays.
	const forLean = (proofText) => proofText.replace(/\\(?:\S+|$)/gm, (m) => ' '.repeat(m.length));
	const buildDoc = (proofText) => levelDocument(level, forLean(proofText), { rules: settings.rules });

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
		lastTypeAt = Date.now();
		typingLine = cursor.line;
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
	// A block the player is still writing at the end of the proof (a bullet or `have … := by` reaching
	// the last line, `induction … with` whose arms are still being added) is unfinished, not wrong:
	// like the theorem's own "unsolved goals", it marks no line and the status counts its goals.
	// The last editor line of the block that starts on editor line l (deeper-indented lines after it).
	function blockEnd(l) {
		const lines = (editor?.text ?? currentProof()).split('\n');
		// A statement continued on deeper-indented lines (`have h : … →` / `    … := by`): the block
		// belongs to the line the statement starts on.
		while (l > 0 && lines[l].trim() && !/(\bby|=>)\s*$/.test(lines[l - 1]) && !/^\s*·/.test(lines[l]) && lineIndentOf(lines[l]) > lineIndentOf(lines[l - 1])) l--;
		const ind = lineIndentOf(lines[l] ?? '');
		let end = l;
		for (let j = l + 1; j < lines.length; j++) {
			if (!lines[j].trim()) continue;
			if (lineIndentOf(lines[j]) > ind) end = j;
			else break;
		}
		return end;
	}
	// The same, for a message's range, as a document line.
	const blockEndDoc = (m) => (m.range.start.line >= doc.proofLine ? doc.proofLine + blockEnd(fromDoc(m.range.start).line) : m.range.end.line);
	function isPending(m) {
		if (mode !== 'editor') return false;
		const lines = (editor?.text ?? '').split('\n');
		let last = lines.length - 1;
		while (last > 0 && !lines[last].trim()) last--;
		if (m.unsolved && !isTopUnsolved(m)) return blockEnd(editorRange(m).line0) >= last;
		// `| zero =>` just typed as the last line: its tactics come next.
		if (/^unexpected end of input/.test(m.message) && /=>\s*$/.test(lines[last] ?? '') && editorRange(m).line0 >= last) return true;
		if (/^Alternative `[^`]+` has not been provided/.test(m.message)) {
			const r = editorRange(m);
			const ind = lineIndentOf(lines[r.line0] ?? '');
			for (let l = r.line0 + 1; l <= last; l++) {
				const s = lines[l];
				if (s.trim() && lineIndentOf(s) <= ind && !(lineIndentOf(s) === ind && s.trim().startsWith('|'))) return false;
			}
			return true;
		}
		return false;
	}
	function editorRange(m) {
		const lines = (editor?.text ?? currentProof()).split('\n');
		let last = lines.length - 1;
		while (last > 0 && !lines[last].trim()) last--;
		const endOfText = { line: last, col: (lines[last] ?? '').length };
		const a = fromDoc(m.range.start);
		const b = fromDoc(m.range.end);
		if (m.sorry) {
			// "declaration uses `sorry`" is reported on the theorem's name: mark the `sorry` itself.
			for (let l = 0; l <= last; l++) {
				const k = (lines[l] ?? '').search(/\bsorry\b/);
				if (k >= 0) return { line0: l, col0: k, line1: l, col1: k + 5 };
			}
		}
		if (a.line >= 0 && a.line < b.line && a.col >= (lines[a.line] ?? '').trimEnd().length) {
			// A parse error from the end of one line into the next (an unclosed bracket): the spot is the
			// end of the first line, not the (correct) next one.
			const len = (lines[a.line] ?? '').trimEnd().length;
			return { line0: a.line, col0: Math.max(0, len - 1), line1: a.line, col1: len };
		}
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
		// `ring` that fails says "Try this: ring_nf" (an info) and Lean reports the goal as unsolved at
		// the enclosing block: make it an error on the `ring` line and drop the block's message.
		const rings = list.filter((m) => /^Try this:\s*(\[apply\]\s*)?ring_nf/.test(m.message));
		if (rings.length) {
			list = list
				.filter((m) => !(m.unsolved && rings.some((r) => cmp(m.range.start, r.range.start) <= 0 && r.range.start.line <= blockEndDoc(m))))
				.map((m) => (rings.includes(m) ? { ...m, severity: 'error', message: t('msg.ringFailed') } : m));
		}
		// A parse error inside a block makes Lean report the block unfinished / its arms missing: noise.
		const parse = list.filter((m) => m.severity === 'error' && /^unexpected |expected /.test(m.message));
		list = list.filter((m) => !((m.unsolved || /^Alternative `/.test(m.message)) && parse.some((e) => cmp(m.range.start, e.range.start) <= 0 && cmp(e.range.start, m.range.end) <= 0)));
		// An unknown name makes the tactic around it fail too ("`x✝ : ?m.2` is not an inductive datatype"):
		// keep only the unknown name.
		const unknownLines = new Set(list.filter((m) => /^Unknown (identifier|constant)/i.test(m.message)).map((m) => m.range.start.line));
		list = list.filter((m) => !(unknownLines.has(m.range.start.line) && !/^Unknown (identifier|constant)/i.test(m.message) && /\?m\.\d|\?\w+\.\d/.test(m.message)));
		const firstError = list.find((m) => m.severity === 'error' && !m.unsolved && !/^Alternative `/.test(m.message));
		const ruleRanges = new Set(list.filter((m) => m.rule).map((m) => JSON.stringify(m.range)));
		const parseError = list.some((m) => m.severity === 'error' && /^unexpected |expected /.test(m.message));
		const seen = new Set();
		return list.filter((m) => {
			const key = `${m.severity}|${JSON.stringify(m.range)}|${m.message}`;
			if (seen.has(key)) return false;
			seen.add(key);
			if (parseError && /^typeclass instance problem is stuck/.test(m.message)) return false;
			if (/^no goals to be solved/i.test(m.message) && firstError && firstError !== m) return false;
			if (!m.rule && ruleRanges.has(JSON.stringify(m.range)) && m.severity === 'error') return false;
			return true;
		});
	}

	// Squiggles and message list for the editor. While the player is typing on a line, its own errors
	// (a half-typed word is always one) wait until they pause, as in lean.nvim's insert mode.
	let editorMessages = [];
	let lastTypeAt = 0;
	let typingLine = -1;
	let holdTimer = 0;
	const HOLD_MS = 700;
	function renderDecorations() {
		if (mode !== 'editor') return;
		const wait = HOLD_MS - (Date.now() - lastTypeAt);
		const held = wait > 0 ? (m) => {
			const r = editorRange(m);
			return r.line0 <= typingLine && typingLine <= r.line1;
		} : () => false;
		const shown = editorMessages.filter((m) => !held(m));
		editor?.setDiagnostics(
			shown.map((m) => {
				const r = editorRange(m);
				return { line0: r.line0, col0: r.col0, line1: r.line1, col1: r.col1, severity: m.severity, message: m.message };
			})
		);
		renderMessages(shown);
		clearTimeout(holdTimer);
		if (wait > 0 && shown.length !== editorMessages.length) holdTimer = setTimeout(renderDecorations, wait + 20);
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
			const visible = cleanMessages(parsed.messages.filter((m) => (inProof(m.range) || m.severity === 'error') && !isTopUnsolved(m) && !isPending(m))).filter((m) => !(doc.empty && (m.unsolved || m.sorry)));
			editorMessages = visible;
			errorLines = new Set(visible.filter((m) => m.severity === 'error' && !/^Alternative `/.test(m.message) && (!m.unsolved || editorRange(m).line0 === editorRange(m).line1)).flatMap((m) => {
				const r = editorRange(m);
				return Array.from({ length: r.line1 - r.line0 + 1 }, (_, i) => r.line0 + i);
			}));
			renderDecorations();
			updateCursor();
		} else {
			// Step statuses from the messages inside each step.
			const ranges = stepRanges();
			steps = steps.map((s, i) => {
				const ms = parsed.messages.filter((m) => (!m.unsolved || m.range.start.line >= ranges[i].start.line) && overlaps(m.range, ranges[i]));
				// "declaration uses `sorry`" is reported on the theorem's name, outside every step.
				const sorry = /\bsorry\b/.test(s.text);
				return { ...s, status: ms.some((m) => m.severity === 'error') ? 'error' : sorry || ms.some((m) => m.severity === 'warning') ? 'warning' : 'ok', messages: ms };
			});
			tw.setSteps(steps, tw.selected > steps.length || tw.selected === steps.length - 1 ? steps.length : tw.selected);
			await loadStepGoals(my);
			if (my !== seq) return;
			showStepGoals();
			renderHints();
			// Errors anywhere (inside steps too: a proof from the editor or saved progress can have them),
			// except the theorem's own "unsolved goals" (the proof just isn't finished).
			renderMessages(cleanMessages(parsed.messages.filter((m) => m.severity === 'error' && !isTopUnsolved(m))));
		}
		onVerdict();
	}

	function onVerdict() {
		const v = verdict;
		const counted = mode === 'editor' ? editorMessages : cleanMessages(parsed.messages);
		const errors = counted.filter((m) => m.severity === 'error' && !(m.unsolved && doc.empty) && !isTopUnsolved(m)).length;
		const top = parsed.messages.find(isTopUnsolved);
		const pendingGoals = parsed.messages.filter((m) => m.unsolved && isPending(m)).reduce((n, m) => n + goalsFromUnsolved(m.message).length, 0);
		const left = doc.empty ? 0 : (top ? goalsFromUnsolved(top.message).length : 0) + pendingGoals + (mode === 'editor' ? missingArms().length : 0);
		if (v === 'solved') setStatus(t('goals.solved'), 'ok');
		else if (v === 'ruleBroken') setStatus(t('level.solved'), 'warn');
		else if (errors) setStatus(`${errors} ${errors === 1 ? 'error' : 'errors'}`, 'error');
		else if (left) setStatus(t(left === 1 ? 'level.goalLeft' : 'level.goalsLeft', { n: left }), '');
		else if (!doc.empty && parsed.messages.some((m) => m.sorry && inProof(m.range))) setStatus(t('level.unfinished'), 'warn');
		else setStatus('', '');
		noteCheck(level.id, v, errors, counted.find((m) => m.severity === 'error' && !m.unsolved && !isTopUnsolved(m))?.message ?? (errors ? counted.find((m) => m.severity === 'error')?.message : null), {
			proof: currentProof(),
			messages: counted.map((m) => ({ line: fromDoc(m.range.start).line + 1, col: fromDoc(m.range.start).col + 1, severity: m.severity, message: m.message }))
		});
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
		const gym = isGym(level);
		const next = gym ? gymNext(level) : nextLevel(level);
		const w = level.worldObj;
		const nextWorlds = next ? [] : childWorlds(w).filter(Boolean);
		const nextBtn = gym && isDrawn(level) && canDraw()
			? h('a.btn.primary', { href: href.gym(), on: { click: drawNext } }, icon('shuffle', 16), t('gym.next'))
			: gym && !next
			? h('a.btn.primary', { href: href.gym() }, t('gym.back'), icon('gym', 16))
			: next
			? h('a.btn.primary', { href: href.level(next.id) }, t('level.next'), icon('arrowRight', 16))
			: nextWorlds[0]
				? h('a.btn.primary', { href: href.world(nextWorlds[0].id) }, t('level.nextWorld', { world: nextWorlds[0].title }), icon('arrowRight', 16))
				: h('a.btn.primary', { href: href.map() }, t('level.backToMap'), icon('map', 16));
		clear(
			success,
			h('div.success-head', h('span.success-icon', icon('check', 20)), h('div', h('h3', t('level.solved')), h('p.muted', gym ? `${w.title} · ${level.title}` : `${w.title} · ${t('level.of', { n: level.index, total: w.levels.length })}`))),
			h('div.success-actions', gym ? h('a.btn', { href: href.gym(isDrawn(level) ? null : w.id) }, icon('gym', 16), t('gym.title')) : next ? h('a.btn', { href: href.world(w.id) }, icon('map', 16), w.title) : null, nextBtn)
		);
		success.hidden = false;
		unmask();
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

	function finishReject(messages, prevDoc) {
		doc = prevDoc;
		setChecking(false);
		setStatus(lastStatus[0], lastStatus[1]);
		return { ok: false, messages };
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
		// GameKit reports hints at every step: none yet means Lean said "done" before its diagnostics
		// arrived. Wait for them rather than judge the step on an empty list.
		let p = parseDiagnostics(r.diagnostics);
		for (let i = 0; i < 30 && !plainMode && !p.hints.length && p.solvedFlag !== true; i++) {
			await new Promise((res) => setTimeout(res, 100));
			if (my !== seq) return { ok: false };
			p = parseDiagnostics(diagnosticsFor(r.version));
		}
		const prevDoc = doc;
		doc = d;
		const range = stepRanges(cand).at(-1);
		// Errors from the new step; "unsolved goals" counts when it is inside the step (a bullet or
		// `have … := by` left unfinished), not the theorem's own (the proof just isn't done yet).
		const errs = p.messages.filter((m) => m.severity === 'error' && cmp(m.range.end, range.start) >= 0 && (!m.unsolved || m.range.start.line >= range.start.line));
		if (errs.length) {
			// Lean's own errors if there are any; a block that is only unfinished gets a note on what to
			// do rather than Lean's goal dump.
			const lean = cleanMessages(errs.filter((m) => !m.unsolved));
			if (!lean.length) return finishReject([{ severity: 'info', guidance: true, message: t('tw.unfinished') }], prevDoc);
			return finishReject(lean, prevDoc);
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
		goalsTitle.textContent = '';
		renderHints();
		renderMessages();
		// Lean doesn't have the current text yet: its goals would be for the old one.
		if (checking) {
			goalsBody.classList.add('dim');
			return;
		}
		goalsBody.classList.remove('dim');
		const slow = setTimeout(() => my === cursorSeq && goalsBody.classList.add('dim'), 150);
		const r = await cursorGoals(cursor.line, cursor.col);
		clearTimeout(slow);
		if (my !== cursorSeq) return;
		goalsBody.classList.remove('dim');
		// A half-typed line that doesn't parse (`in` on the way to `intro`) leaves Lean with no proof
		// state at all: keep showing the last goals rather than blinking to "no goals" and back.
		if (!r.goals?.length && errorLines.has(cursor.line) && goalsBody.querySelector('.goal')) return;
		const done = r.goals && !r.goals.length;
		// A line after the proof was already finished ("no goals to be solved" on it).
		const extraLine = editorMessages.some((m) => /^no goals to be solved/i.test(m.message) && editorRange(m).line0 === cursor.line);
		const extraAt = editorMessages.find((m) => /^no goals to be solved/i.test(m.message))?.range;
		const finishesHere = done && !extraLine && extraAt && !r.remaining?.length && r.stoppedAt === undefined && editorRange({ range: extraAt, message: '' }).line0 > cursor.line && !editorMessages.some((m) => m.severity === 'error' && !/^no goals to be solved/i.test(m.message));
		const solved = done && verdict === 'solved' && !r.remaining?.length && r.last;
		clear(
			goalsBody,
			renderGoals(r.goals ? { goals: r.goals } : null, {
				solvedText: solved
					? t('goals.solved')
					: finishesHere
						? t('goals.doneHere')
					: r.stoppedAt !== undefined
						? t('goals.stopped', { n: r.stoppedAt + 1 })
						: r.remaining?.length
						? t('goals.caseDone')
						: extraLine
							? t('goals.alreadyDone')
							: r.last && parsed?.messages.some((m) => m.sorry) && !parsed.messages.some((m) => m.severity === 'error')
							? t('goals.sorryDone')
							: r.last && editorMessages.some((m) => m.severity === 'error')
							? t('goals.fixErrors')
							: r.stepDone && !(verdict === 'solved' && r.last)
								? t('goals.stepDone')
								: t('goals.none'),
				note: r.missing?.length ? t('goals.missingArms', { cases: r.missing.map((c) => '`' + c + '`').join(', ') }) : null,
				remaining: done ? r.remaining : null,
				neutral: done && !solved && !r.remaining?.length && (r.stoppedAt !== undefined || extraLine || (r.last && editorMessages.some((m) => m.severity === 'error'))),
				closed: r.closed,
				empty: t('goals.none')
			})
		);
	}

	// Where to read the proof state for the editor cursor. Lean answers for an exact position; where
	// that answer is no help to a player, read it nearby instead (both goals and hints use this):
	//   blank line            the state after the line above (where the next tactic goes)
	//   failing / half-typed  the state after the line above (Lean's answer on the line is error recovery)
	//   empty bullet `·`      just before the bullet (its first goal is the one the bullet takes)
	//   in the indentation    the start of the line's tactic
	// Returns { L, C, kind } in editor coordinates.
	function cursorState(line, col) {
		const lines = (editor?.text ?? '').split('\n');
		const text = (l) => lines[l] ?? '';
		const L0 = Math.min(line, lines.length - 1);
		const prev = (l) => {
			let k = l - 1;
			while (k >= 0 && !text(k).trim()) k--;
			return k;
		};
		const above = (l, kind) => {
			const k = prev(l);
			return k >= 0 ? { L: k, C: text(k).length, kind } : { L: 0, C: 0, kind: 'start' };
		};
		if (!text(L0).trim()) return above(L0, 'blank');
		if (/^\s*·\s*$/.test(text(L0)) && col > text(L0).indexOf('·')) return { L: L0, C: text(L0).indexOf('·'), kind: 'bullet' };
		if (errorLines.has(L0)) return above(L0, 'error');
		return { L: L0, C: Math.max(col, contentCol(text(L0))), kind: 'normal' };
	}

	// The goals to show for the editor cursor (see cursorState), and where Lean answers "no goals",
	// what is still open around it. Returns { goals: string[] | null, remaining, closed, stepDone,
	// missing, last: no proof line follows }.
	async function cursorGoals(line, col) {
		const lines = (editor?.text ?? '').split('\n');
		const text = (l) => lines[l] ?? '';
		const nextLine = (from, maxIndent) => {
			for (let j = from + 1; j < lines.length; j++) if (text(j).trim() && lineIndent(text(j)) <= maxIndent) return j;
			return -1;
		};
		const st = cursorState(line, col);
		const { L, C } = st;
		const last = nextLine(L, Infinity) < 0;
		const g = await goalsAt(st.kind === 'start' ? { line: doc.proofLine, character: doc.indent } : toDoc(L, C));
		const goals = Array.isArray(g?.goals) ? g.goals : null;
		if (st.kind === 'bullet') return { goals: goals?.length ? [goals[0]] : goals, last };
		const L0 = Math.min(line, lines.length - 1);
		if (st.kind === 'error' && goals && !goals.length) {
			// After the line above, nothing is left, yet this line fails: e.g. a `calc` step (a term,
			// not a tactic). The goal the failing tactic was given is at the error itself.
			const e = editorMessages.find((m) => m.severity === 'error' && !m.unsolved && editorRange(m).line0 === L0);
			const at = e ? await goalsAt(toDoc(L0, editorRange(e).col0)) : null;
			if (at?.goals?.length) return { goals: at.goals, last, failed: true };
		}
		if (!goals || st.kind === 'start') return { goals, last };
		if (/\bby\s*$/.test(text(L)) && C >= text(L).trimEnd().length) {
			// The end of `have h : T := by` whose block is still empty: its goal, not the one after it.
			const u = (parsed?.messages ?? []).find((m) => m.unsolved && !isTopUnsolved(m) && editorRange(m).line0 === L);
			if (u) return { goals: goalsFromUnsolved(u.message), last };
		}
		if (goals.length) {
			// The line's tactic closed a goal and others are left (e.g. `exact hp` after `constructor`).
			const start = contentCol(text(L));
			const before = C > start ? await goalsAt(toDoc(L, start)) : null;
			return { goals, last, closed: (before?.goals?.length ?? 0) > goals.length };
		}
		// No goals because Lean stopped at an earlier error in this block: these lines never ran.
		const stop = editorMessages
			.filter((m) => m.severity === 'error' && !m.unsolved && !/^Alternative `/.test(m.message))
			.map((m) => editorRange(m).line0)
			.filter((E) => E < L && Array.from({ length: L - E }, (_, i) => text(E + 1 + i)).every((s) => !s.trim() || lineIndent(s) >= lineIndent(text(E))))
			.at(-1);
		if (stop !== undefined) return { goals, last, stoppedAt: stop };
		// No goals here. What is still open? First the innermost block around this line that Lean says
		// is unfinished (a bullet or `have … := by` whose other goals remain).
		const inner = (parsed?.messages ?? [])
			.filter((m) => m.unsolved && !isTopUnsolved(m))
			.map((m) => ({ m, r: editorRange(m) }))
			.filter(({ r }) => r.line0 < L && L <= blockEnd(r.line0))
			.sort((a, b) => b.r.line0 - a.r.line0)[0];
		if (inner) return { goals, remaining: goalsFromUnsolved(inner.m.message), last };
		// Then the goals after the enclosing block: at the next line outside it.
		let j = nextLine(L, contentCol(text(L)) - 1);
		// A one-line `have h : T := by tac`: the next line at the same depth.
		if (j < 0 && /:=\s*by\b/.test(text(L))) j = nextLine(L, lineIndent(text(L)));
		if (j >= 0) {
			const after = await goalsAt(toDoc(j, lineIndent(text(j))));
			if (after?.goals?.length) return { goals, remaining: after.goals, last };
		}
		// Nothing follows: the theorem's own "unsolved goals" error lists what is left.
		const top = parsed?.messages.find(isTopUnsolved);
		if (top && nextLine(L, Infinity) < 0) return { goals, remaining: goalsFromUnsolved(top.message), last };
		// A `calc` step's proof, or an arm with others still to write: this part is done.
		return { goals, last, stepDone: true, missing: missingArms(L) };
	}
	// Arms not written yet, of the `induction`/`cases … with` around editor line L (all, without L).
	const missingArms = (L = null) =>
		[...new Set((parsed?.messages ?? []).filter((m) => {
			if (!/^Alternative `/.test(m.message)) return false;
			if (L === null || mode !== 'editor') return true;
			const r = editorRange(m);
			return r.line0 <= L && L <= blockEnd(r.line0);
		}).flatMap((m) => [...m.message.matchAll(/Alternative `([^`]+)` has not been provided/g)].map((x) => x[1])))];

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
		let { L, C, kind } = cursorState(cursor.line, cursor.col);
		// An arm header (`| succ k ih =>`) has no step of its own: use its first tactic's hints.
		if (kind === 'normal' && /^\s*\|.*=>\s*$/.test(lines[L] ?? '') && (lines[L + 1] ?? '').trim()) [L, C] = [L + 1, contentCol(lines[L + 1])];
		const pos = kind === 'start' ? { line: doc.proofLine - 1, character: 1e6 } : toDoc(L, C);
		// The report there can be an empty one (a step's "after" state with no matching hint): then
		// the closest earlier report that has hints.
		let best = null;
		for (const e of parsed.hints) if (cmp(e.range.end, pos) <= 0 && e.hints.length) best = e;
		return best ?? hintsAt(parsed.hints, { line: doc.proofLine - 1, character: 1e6 });
	}

	// Where the player asked for a hint: the whole proof, the cursor (editor) or step (typewriter), the
	// line of the step the hint belongs to, and the hint's text (web/telemetry.js).
	function hintContext(entry, hint) {
		const at = entry?.range ? fromDoc(entry.range.start) : null;
		return {
			mode,
			line: mode === 'editor' ? cursor.line + 1 : null,
			col: mode === 'editor' ? cursor.col + 1 : null,
			step: mode === 'typewriter' ? tw.selected + 1 : null,
			stepLine: at && at.line >= 0 ? at.line + 1 : null,
			hint: hint?.text ?? null,
			proof: currentProof()
		};
	}

	const hintsBox = h('section.hints', { 'aria-label': t('level.hints'), 'aria-live': 'polite' });
	function renderHints() {
		if (!level) return;
		const entry = currentHints();
		// GameKit reports every reference hint whose goal matches, earliest first; the step the player
		// is on is the last group (a visible hint and the hidden ones after it).
		const all = entry?.hints ?? [];
		// A group starts at a visible hint, or where the ids jump (a step whose hints are all hidden).
		const start = all.findLastIndex((x, i) => !x.hidden || (i > 0 && x.id !== all[i - 1].id + 1));
		const list = start > 0 ? all.slice(start) : all;
		// Nothing is shown until asked for: each click reveals the next hint at this step, in
		// source order (the nudge first, the explicit tactic last).
		const key = list[0]?.text ?? '';
		const shown = Math.min(list.length, hintsRevealed(level.id, key));
		const items = list.slice(0, shown);
		const left = list.length - shown;
		clear(
			hintsBox,
			h('h2.section-title', t('level.hints')),
			items.map((x, i) => h(`div.hint-card${i ? '.hint-hidden' : ''}`, md(x.text))),
			!parsed
				? h('p.muted.small', t('level.waiting'))
				: !list.length
					? verdict === 'solved' ? null : h('p.muted.small', t('level.noHints'))
					: left
						? h(
								'button.btn.btn-sm.more-help',
								{ type: 'button', on: { click: () => (revealHint(level.id, key, shown + 1), noteHint(level.id, shown + 1, list.length, hintContext(entry, list[shown])), renderHints()) } },
								shown ? t('level.moreHelpLeft', { n: left }) : t('level.firstHint')
							)
						: null
		);
	}

	// ---- rendering pieces -----------------------------------------------------------------------------
	// A gym problem's crumbs: its set is named only when it was opened from there.
	function gymHeader() {
		const w = level.worldObj;
		document.title = `${shownTitle(level)} · ${t('gym.title')} · ${t('app.title')}`;
		setCrumbs([{ label: t('gym.title'), href: href.gym() }, isDrawn(level) && isMasked(level) ? null : { label: w.title, href: href.gym(w.id) }, { label: shownTitle(level) }].filter(Boolean));
	}
	// Solved or revealed: the title, set and source of a blind problem appear.
	function unmask() {
		if (!isGym(level) || isMasked(level)) return;
		gymHeader();
		guideBody.querySelector('.level-head')?.replaceWith(levelHead());
		renderStatement();
	}
	function levelHead() {
		const w = level.worldObj;
		const masked = isMasked(level);
		return h(
			'div.level-head',
			level.difficulty ? h('p.eyebrow', h('span.difficulty', { title: t('gym.difficulty') }, '★'.repeat(level.difficulty) + '☆'.repeat(Math.max(0, 3 - level.difficulty)))) : null,
			h('h1.level-title', shownTitle(level)),
			masked
				? h(
						'button.gym-reveal',
						{
							type: 'button',
							on: {
								click: () => {
									revealTitle(level);
									unmask();
								}
							}
						},
						t('gym.reveal')
					)
				: !masked && isGym(level) && level.family
					? h('p.gym-family-note', level.family)
					: null
		);
	}

	function renderGuide() {
		clear(
			guideBody,
			levelHead(),
			level.intro ? h('div.intro', md(level.intro)) : null,
			hintsBox
		);
		renderHints();
		renderGuideConclusion(false);
	}
	// After solving: the conclusion, and the same proof as a mathematician would write it.
	function renderGuideConclusion(show) {
		conclusionBox.hidden = !show;
		if (conclusionBox.hidden) return delete conclusionBox.dataset.level, clear(conclusionBox);
		if (conclusionBox.dataset.level === level.id) return;
		conclusionBox.dataset.level = level.id;
		clear(
			conclusionBox,
			level.conclusion ? md(level.conclusion) : null,
			level.paper ? h('details.on-paper', { open: true }, h('summary', t('level.onPaper')), md(level.paper)) : null,
			notesCard(level.id)
		);
	}

	// The player's own record of a solved level: how hard it was (1–10) and notes. Kept with the
	// progress, so the cloud backup carries it to other devices.
	function notesCard(id) {
		const p = levelProgress(id);
		let rating = p?.rating ?? null;
		const row = h('div.rate-row', { role: 'group', 'aria-label': t('notes.difficulty') });
		const paint = () =>
			clear(
				row,
				Array.from({ length: 10 }, (_, i) =>
					h(`button.gym-chip.rate${i + 1 === rating ? '.is-active' : ''}`, { type: 'button', 'aria-pressed': String(i + 1 === rating), on: { click: () => (setRating(id, (rating = rating === i + 1 ? null : i + 1)), paint()) } }, String(i + 1))
				)
			);
		paint();
		const later = debounce((v) => setNotes(id, v), 400);
		const box = h('textarea.my-notes-text', { rows: 4, placeholder: t('notes.placeholder'), 'aria-label': t('notes.label'), on: { input: (e) => later(e.target.value), change: (e) => setNotes(id, e.target.value) } });
		box.value = p?.notes ?? '';
		// Where the notes are kept: in the cloud backup (on by itself after the first note) or only here.
		const kept = h('span.my-notes-kept');
		const paintKept = (s) =>
			clear(
				kept,
				s.code
					? [t(s.error ? 'notes.cloudPending' : 'notes.cloud'), ' ', h('button.my-notes-copy', { type: 'button', on: { click: () => navigator.clipboard?.writeText(s.code).then(() => toast(t('cloud.copied'))) } }, t('notes.copyCode'))]
					: t('notes.local')
			);
		paintKept(syncState());
		const stop = onSync((s) => (kept.isConnected ? paintKept(s) : stop()));
		return h('section.my-notes', h('div.my-notes-title', t('notes.mine')), h('div.rate-label', h('span', t('notes.difficulty')), h('span.muted', t('notes.scale'))), row, box, h('div.my-notes-foot', kept, h('a.my-notes-all', { href: href.notes() }, t('notes.all'))));
	}

	function renderStatement() {
		clear(
			statement,
			isSolved(level.id) ? h('span.done-chip', icon('check', 12), t('level.solvedBefore')) : null,
			level.description ? h('div.statement-text', md(shownDescription(level))) : null,
			h('pre.code.statement-code', h('code', highlightLean(`theorem ${shownName(level)} ${level.signature} := by`)))
		);
	}

	async function switchMode(m) {
		if (m === mode) return;
		const text = currentProof();
		mode = m;
		setSetting('mode', m);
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
		const twStep = (m) => {
			const i = stepRanges().findIndex((r) => overlaps(m.range, r));
			return i >= 0 ? i : null;
		};
		const lineOf = (m) => (mode === 'editor' ? editorRange(m).line0 : twStep(m));
		const where = (m) => (lineOf(m) === null ? '' : mode === 'editor' ? t('msg.line', { n: lineOf(m) + 1 }) : t('msg.step', { n: lineOf(m) + 1 }));
		const here = (m) => {
			if (mode !== 'editor') return true;
			const r = editorRange(m);
			// A block's "unsolved goals" spans the block: show it in full on its first line only.
			return m.unsolved ? cursor.line === r.line0 : r.line0 <= cursor.line && cursor.line <= r.line1;
		};
		const full = all.filter(here);
		const chipKeys = new Set();
		const elsewhere = all.filter((m) => !here(m)).filter((m) => {
			const k = `${m.severity}|${m.unsolved}|${lineOf(m)}`;
			return !chipKeys.has(k) && chipKeys.add(k);
		});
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
								h('div.msg-head', h('span.msg-dot'), h('span.msg-sev', t(`msg.${m.severity}`)), lineOf(m) !== null ? h('span.msg-loc', where(m)) : null),
								m.unsolved ? h('div.msg-body', h('p.msg-prose', t('msg.blockUnfinished')), h('div.msg-goals', goalsFromUnsolved(m.message).map((g) => goalEl(parseGoal(g))))) : leanMessage(m.message)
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
								lineOf(m) !== null ? ` · ${where(m)}` : ''
							)
						)
					)
				: null
		);
	}

	function renderGymLock() {
		const need = isGym(level) && !isReady(level) ? missing(level) : null;
		gymLock.hidden = !need;
		sheet.classList.toggle('is-gym-locked', !!need);
		if (!need) return clear(gymLock);
		if (document.activeElement?.closest?.('.cm-editor')) document.activeElement.blur();
		clear(
			gymLock,
			h(
				'div.gym-lock-card',
				h('h3', icon('lock', 16), t('gym.lockTitle')),
				h('p', t('gym.lockBody')),
				h(
					'ul.gym-lock-list',
					need.map((m) =>
						h(
							'li',
							h('a', { href: href.level(m.next.id) }, t(m.whole ? 'gym.lockWhole' : 'gym.lockPart', { world: m.world.title, level: m.last.title })),
							h('span.muted', t('gym.lockDone', { done: m.done, total: m.total }))
						)
					)
				),
				h('div.gym-lock-actions', h('a.btn.primary', { href: href.level(need[0].next.id) }, t('gym.lockGo'), icon('arrowRight', 16))),
				h('p.muted.gym-lock-any', t('gym.lockAny'))
			)
		);
	}

	function renderNotices(recheckFailed = false) {
		const w = level.worldObj;
		renderGymLock();
		const parts = [];
		if (!worldRecommended(w) && !progress.worlds[w.id]?.goAhead) {
			parts.push(
				h(
					'div.ahead-pop',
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
		const gym = isGym(level);
		const drawn = isDrawn(level);
		const prev = gym ? gymPrev(level) : prevLevel(level);
		const next = gym ? gymNext(level) : nextLevel(level);
		const anew = drawn && !next && canDraw();
		setPageTools(
			h(
				'div.level-nav',
				prev
					? h('a.icon', { href: href.level(prev.id), title: `${t('nav.prev')} (Alt+←)`, 'aria-label': t('nav.prev') }, icon('left', 20))
					: h('span.icon.disabled', { 'aria-hidden': 'true' }, icon('left', 20)),
				drawn ? h('span.icon', { title: t('gym.random') }, icon('shuffle', 16)) : h(
					'button.btn.btn-sm.levels-btn',
					{ type: 'button', 'aria-haspopup': 'dialog', title: t('nav.levels'), on: { click: toggleDrawer } },
					`${level.index} / ${level.worldObj.levels.length}`
				),
				anew
					? h('a.icon', { href: href.gym(), title: `${t('gym.next')} (Alt+→)`, 'aria-label': t('gym.next'), on: { click: drawNext } }, icon('right', 20))
					: next
					? h('a.icon', { href: href.level(next.id), title: `${t('nav.next')} (Alt+→)`, 'aria-label': t('nav.next') }, icon('right', 20))
					: h('span.icon.disabled', { 'aria-hidden': 'true' }, icon('right', 20))
			)
		);
	}

	function drawNext(e) {
		const l = draw();
		if (!l) return;
		e?.preventDefault();
		go(href.level(l.id));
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
				isGym(level) ? h('a.btn.btn-sm.drawer-map', { href: href.gym(w.id) }, icon('gym', 14), t('gym.title')) : h('a.btn.btn-sm.drawer-map', { href: href.world(w.id) }, icon('map', 14), t('nav.map'))
			)
		);
		drawer.hidden = false;
		drawer.querySelector('.current')?.focus();
		drawer.addEventListener('click', (e) => e.target.closest('a') && closeDrawer(), { once: true });
	}
	function closeDrawer() {
		drawer.hidden = true;
	}

	// Shows another proof text in the editor (or as typewriter steps) and checks it.
	let loadedProof = '';
	function showProof(text) {
		loadedProof = text;
		currentEdited = true;
		if (mode === 'editor') {
			editor.setDoc(text);
			caretToEnd(text);
		} else {
			steps = splitSteps(text).map((x) => ({ text: x, status: 'ok' }));
			tw.setSteps(steps);
			tw.hideError();
		}
		recheck();
	}

	function showHistory() {
		if (!level) return;
		const e = levelProgress(level.id);
		const current = currentProof();
		const items = [];
		if (e?.solvedProof && e.solvedProof !== current) items.push({ proof: e.solvedProof, at: e.solvedAt, solved: true });
		for (const x of e?.history ?? []) if (x.proof !== current && x.proof !== e.solvedProof) items.push(x);
		const when = (at) => (at ? new Date(at).toLocaleString(undefined, { dateStyle: 'medium', timeStyle: 'short' }) : '');
		modal({
			title: t('level.history'),
			className: 'history',
			build: (close) =>
				h(
					'div.dialog-body',
					!items.length
						? h('p.muted', t('level.historyEmpty'))
						: h(
								'ul.history-list',
								items.map((x) =>
									h(
										'li.history-item',
										h(
											'div.history-head',
											x.solved ? h('span.solved', icon('check', 14), ' ', t('level.historySolved')) : null,
											h('span', when(x.at)),
											h(
												'button.btn.btn-sm',
												{
													type: 'button',
													on: {
														click: () => {
															restoreProof(level.id, x.proof);
															showProof(x.proof);
															close();
															toast(t('level.restored'));
														}
													}
												},
												t('level.restore')
											)
										),
										h('pre', x.proof)
									)
								)
							)
				)
		});
	}

	async function resetProof() {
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
	}
	setPageMenu(() => [
		level ? [
			{ label: t(`level.modeTo.${mode === 'editor' ? 'typewriter' : 'editor'}`), run: () => switchMode(mode === 'editor' ? 'typewriter' : 'editor') },
			{ label: t('level.history'), run: showHistory },
			{ label: t('level.reset'), run: resetProof }
		] : []
	]);

	// ---- status / overlay -----------------------------------------------------------------------------
	let lastStatus = ['', ''];
	function setStatus(text, kind) {
		if (kind !== 'busy') lastStatus = [text, kind];
		statusEl.textContent = text;
		statusEl.dataset.kind = kind;
	}
	let checkingTimer = 0;
	function setChecking(b) {
		checking = b;
		// "Checking…" only for checks that take a moment: most finish in ~50 ms and would just flicker.
		clearTimeout(checkingTimer);
		if (b) checkingTimer = setTimeout(() => checking && leanPhase?.phase === 'ready' && setStatus(t('lean.checking'), 'busy'), 350);
	}

	let overlayNote = '';
	let leanPhase = null;
	// While Lean downloads or starts, a slim bar under the proof says how long is left; the editor
	// stays usable, so the player can read and start writing. Only a failure covers the proof.
	let rate = null; // { t, got } at the first progress report, for the time estimate
	function eta(s) {
		if (!['download', 'restarting'].includes(s.phase) || !s.total || !s.got) return (rate = null), '';
		const now = performance.now();
		if (!rate || s.got < rate.got) rate = { t: now, got: s.got };
		const secs = now - rate.t > 2000 ? ((s.total - s.got) * (now - rate.t)) / 1000 / (s.got - rate.got || 1) : 0;
		return secs > 0 ? t('lean.eta', { s: secs < 60 ? `${Math.max(5, Math.round(secs / 5) * 5)} s` : `${Math.round(secs / 60)} min` }) : '';
	}
	function renderOverlay() {
		const s = leanPhase;
		if (!s) return;
		const show = s.phase !== 'ready' && s.phase !== 'idle';
		overlay.hidden = !show;
		if (!show) {
			overlayNote = '';
			rate = null;
			return;
		}
		const pct = s.total ? Math.round((100 * s.got) / s.total) : 0;
		const failed = s.phase === 'error' || s.phase === 'unsupported';
		overlay.classList.toggle('slim', !failed);
		const what = failed
			? s.phase === 'unsupported'
				? t('lean.unsupported', { what: s.error })
				: `${t('lean.error')}: ${s.error ?? ''}`
			: s.phase === 'restarting'
				? s.total
					? t('lean.downloadingMore', { mb: Math.round(s.total / 1e6) })
					: t('lean.loadingWorld')
				: s.phase === 'starting' || !s.total
					? t('lean.starting')
					: t('lean.firstDownload', { mb: Math.round(s.total / 1e6) });
		clear(
			overlay,
			h(
				'div.overlay-card',
				failed ? icon('alert', 22) : h('span.spinner', { 'aria-hidden': 'true' }),
				h('div.overlay-text', h('p', what), !failed ? h('p.muted.small', [eta(s), overlayNote, t('lean.keepWriting')].filter(Boolean).join(' ')) : null),
				!failed && s.total ? h('div.progress', { role: 'progressbar', 'aria-valuenow': pct, 'aria-valuemin': 0, 'aria-valuemax': 100 }, h('span', { style: { width: `${pct}%` } })) : null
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
			const gym = isGym(level);
			const target = e.key === 'ArrowLeft' ? (gym ? gymPrev(level) : prevLevel(level)) : gym ? gymNext(level) : nextLevel(level);
			if (!target && e.key === 'ArrowRight' && isDrawn(level)) return drawNext(e);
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
		if (e.key === 'Escape') for (const which of ['guide', 'inv']) peek(which, false);
		const typing = e.target.closest?.('input, textarea, select, .cm-editor');
		if (e.key === '/' && !typing && !e.ctrlKey && !e.metaKey) {
			e.preventDefault();
			if (matchMedia('(max-width: 900px)').matches) setTab('inventory');
			else if (page.classList.contains('inv-collapsed')) peek('inv', true);
			inventory.focusSearch();
		}
	}
	addEventListener('keydown', onKey);
	// With Vim keys there is no "click, then type": a key pressed with the focus on a button, a
	// panel or nowhere belongs to the editor. Text fields and open dialogs keep their keys, and so
	// do Enter, Space, Tab and the arrows, which work the focused control.
	function vimKey(e) {
		if (!settings.vim || mode !== 'editor' || !editor || editor.hasFocus || e.altKey || e.metaKey || e.ctrlKey || e.isComposing) return;
		if (e.key !== 'Escape' && (e.key.length !== 1 || e.key === ' ')) return;
		if (e.target.closest?.('input, textarea, select, [contenteditable="true"]') || document.querySelector('dialog[open]') || !drawer.hidden) return;
		editor.takeKey(e);
	}
	addEventListener('keydown', vimKey, true);
	const unsubSettings = onStore('settings', ({ name, value }) => {
		if (!level) return;
		if (name === 'vim') {
			editor?.setVim(value);
			// The typewriter is a plain text field: Vim keys mean the editor.
			if (value && mode !== 'editor') switchMode('editor');
		}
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
		refresh: () => {
			if (!level) return;
			renderNotices();
			inventory.refresh();
			// The cloud backup brought a newer proof for this level, and the player hasn't typed here yet.
			const stored = levelProgress(level.id)?.proof ?? '';
			const shown = currentProof();
			if (stored !== shown && (shown === loadedProof || shown === replacedByMerge(level.id))) showProof(stored);
		},
		destroy() {
			seq++;
			removeEventListener('keydown', onKey);
			removeEventListener('keydown', vimKey, true);
			glossary.destroy();
			removeEventListener('pointermove', notWriting);
			document.body.classList.remove('is-writing');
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
