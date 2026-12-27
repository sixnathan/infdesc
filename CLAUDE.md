# Notes for Claude

## Where things are
- Repo: github.com/sixnathan/infdesc (public). Local checkout: ~/Desktop/school/infdesc.
- Live site: https://infdesc.sixnathan.com, a Cloudflare Worker named `infdesc` serving static
  assets from `dist/` (see wrangler.jsonc; single-page-app fallback, custom domain route).
- Sibling project: ~/Desktop/school/leaninbrowser (github.com/sixnathan/leaninbrowser, live at
  https://lean.sixnathan.com). It holds the wasm Lean build tooling and the Mathlib-to-wasm build
  under build/mathlib/ that produces this repo's library packs.

## Deploying
- CI: .github/workflows/deploy.yml runs on every push to main: installs Lean + Mathlib (rev
  pinned in the workflow, tag v4.34.1), runs tools/extract.mjs and tools/check-content.mjs over
  every level, fetches packs (scripts/fetch-packs.mjs), builds (npm run build), then
  `wrangler deploy`. Pull requests run everything but the deploy. A full run takes ~20 min.
- Repo secrets: CLOUDFLARE_ACCOUNT_ID (set). CLOUDFLARE_API_TOKEN is NOT set yet, so the CI
  deploy step fails; the owner has to create one ("Edit Cloudflare Workers" template) and run
  `gh secret set CLOUDFLARE_API_TOKEN --repo sixnathan/infdesc` themselves. Secret values can't
  be read back, so the personalsite repo's token can't be copied.
- Manual deploy from the owner's machine: `npm run deploy` (uses the local wrangler OAuth login).

## Library packs
- Built outside CI (hours of wasm compilation), published as GitHub release assets, pinned by
  packs.lock.json (tag, per-file sha256, hash of the lean/ GameKit sources).
- To rebuild after changing lean/GameKit or the world imports, from leaninbrowser:
  `EXTRA_ROOTS=GameKit=$HOME/Desktop/school/infdesc/lean node --stack-size=4000 scripts/mathlib/build.mjs --target=GameKit`
  then `EXTRA_ROOTS=... node scripts/mathlib/pack.mjs --target=GameKit,<world.yaml imports, comma-separated> --out=$HOME/Desktop/school/infdesc/build/packs`
  then here `node scripts/publish-packs.mjs` and commit packs.lock.json. CI fails if lean/
  changed without new packs.
- Imports: every world but the first uses the same list (content/04-numbers/world.yaml's), so moving
  between them never restarts Lean. 00-tutorial imports only GameKit (Dec 2026): a first visit downloads
  ~275 MB instead of ~720 MB, and level.js prefetches the next world's library as soon as Lean is up,
  so entering world 1 costs one ~3 s restart from the cache. Logic worlds used a smaller list until Dec 2026; switching meant
  reloading the library. 2571 modules, 0.58 GB gz. Adding Mathlib.FieldTheory.Finite.Basic (or
  NumberTheory.Wilson) to this list made the wasm Lean hold a thread per declaration (129 threads for
  40 plain theorems, vs 6 without), which exhausted the 128-thread pool and stalled
  levels with many provided theorems. Cause (found Dec 2026): once the libraries pass ~2 GiB of wasm memory, new
  threads live above 2^31, and runtime/lean-worker.js read their addresses back from the Int32Array cleanup
  queue as negative, so finished threads never went back to the pool. Fixed with `thread >>> 0`. The modular world uses Data.Nat.Totient + Algebra.Field.ZMod
  instead. Test a new import with ?debug (heartbeat "running=") on a file of ~40 declarations.

## Layout
- content/NN-world/: world.yaml, one .lean file per level (front matter in a /-! --- -/ block),
  docs/ for inventory items. The world graph follows the book's Preface prerequisite table
  (depends_on = essential, recommends, useful).
- lean/GameKit: rules linter, goal-matched hints, provided theorems. tools/level-doc.mjs builds
  the per-level Lean document the browser runs.
- web/: frontend. runtime/: LeanServer (wasm Lean in a worker). scripts/: build, serve, packs.
- Shortcuts: `blocked_theorems` in a level's front matter locks Mathlib names outside the
  inventory (they would skip the level). tools/scan-shortcuts.mjs finds them (exact?/apply? in each
  level's context, re-checked against the level's real lock list); rerun it after adding levels.
- Local checks: tools/check-native.sh (native Lean against leaninbrowser's Mathlib checkout),
  `node tools/check-content.mjs [-j N] [ids…]`, `npm run serve` (port 8788).

## Owner's rules
- Don't write a README or user-facing docs; the owner writes those.
- Never commit tokens, .env files or the owner's email; run a secrets `git grep` before commits.
- Content is from Clive Newstead's *An Infinite Descent into Pure Mathematics*, CC BY-SA 4.0
  (this repo uses the same licence).
- Known open issues: Safari/WebKit aborts on proofs using `have` (upstream wasm issue);
  `push_neg` is deprecated in this Mathlib, the game teaches `push Not`.

## Cloud backup (Dec 2026)
- worker/index.js is the site's Worker: /api/progress/<code> on D1 `infdesc-progress` (binding DB,
  schema in worker/schema.sql), rows keyed by SHA-256 of the player's random code, compare-and-set
  on `rev`. Everything else goes to the static assets (run_worker_first only for /api/*).
- web/sync.js merges with the cloud copy (store.mergeProgress) on start/focus, pushes after changes.
- Each level keeps solvedProof + up to 12 earlier versions (store.js); toolbar "Earlier versions".

## Lessons, On paper, Gym (Dec 2026)
- `content/<world>/lesson.md`: the world's mathematics as a reading (#/lesson/<id>; linked from the
  map panel and each level's eyebrow). Rendered with headingOffset 0, so `##` is an h2.
- `# On paper` inside a level's trailing `/-! … -/` block (after `# Conclusion`): the informal proof,
  shown after solving (level.paper).
- Gym sets: worlds with `kind: gym` in world.yaml (content/9x-gym-*), optional `courses:`; levels may
  set `difficulty: 1-3` and `tags:`. extract.mjs gives them a `useful` edge to every story world
  (so every tactic/theorem is allowed) and leaves them out of graph/order; game.js puts them in
  `game.gym`, not `game.worlds`/`game.order`. Page: #/gym[/<set>] (web/views/gym.js).
- 90–94 are original problems in the style of 21-127/15-151, 21-128, 15-251 (deliberately not the
  courses' actual psets/exams). 95-gym-drills is generated: `node tools/gen-gym-drills.mjs`.
  96–99 adapt exercises from Newstead's book (CC BY-SA 4.0; attribution in each world.yaml intro).
- Hint strings are Lean strings: double TeX backslashes or use Unicode.
- Info pages (docs/): first line says what the item does; the page shows it on top. Tactic pages have
  ```example fences (goal --- tactics --- result); `node tools/check-docs.mjs` checks them with Lean (4 s).
  Theorem pages (If / Then / how to use) come from Lean itself: tools/shape.lean, run by extract.mjs.
- Gym topics (the filter, and each world's Practise button) come from tags: web/topics.js. extract rejects a
  gym problem whose tags match no topic.
- Gym sections: `group:` in world.yaml (variations | exams | topics | book | drills). `family:` on a level
  groups a set's problems under a heading. 991–994 are Variations (families of 6 on one idea: concrete,
  disguised, other structure, general, sharpness, synthesis), 995–998 mock exams. Statements and titles
  there must not give the idea away. Inspired by MIT OCW exams; text and proofs are our own.

## Gym prerequisites (Dec 2026)
- A gym problem opens only once the player has solved the story levels it builds on (Settings: "Gym
  problems in any order" turns that off). game.json gives each gym level `requires: [{world, through}]`
  (through null = the whole world), computed in tools/extract.mjs from:
  - `needs:` in the problem's front matter: story worlds whose ideas it needs, judged by a reader
    (mathematics and proof technique; minimal, prerequisites of listed worlds are left out);
  - the levels that introduce the tactics, theorems and definitions its reference proof uses;
  - the Lean syntax its reference proof uses (tools/concepts.mjs: `fun`, ⟨⟩, `h.1`, `h.elim`, `rfl`
    as a term, a type or relation as an argument, ...), each with the story level that teaches it.
    extract warns when a story level uses a concept before its teacher is reachable.
- web/gym.js `missing(l)` / `isReady(l)`: random draws pick ready problems only; set lists show a lock
  and "Needs …"; topic tiles say how many are ready or after which world the first opens; a locked
  problem's page covers the proof with the levels to solve first (renderGymLock in views/level.js).
- Dec 2026 review: every gym problem was read for topic fit (a problem is under a topic only if
  practising it is the point), difficulty and needs; 28 duplicates/trivial ones moved to
  drafts/gym-dropped/, and those whose proofs needed untaught Mathlib API or syntax were restated.
  relations.every-relation (plugging a type and a relation into a ∀) was added for the gym's sake.

## Performance and loading (Dec 2026)
- scripts/build.mjs ships game.json with the levels' name lists as indexes into `names` (packGame;
  web/game.js unpacks): 9.9 MB -> 4.7 MB. build/game/game.json, which the tools read, is unchanged.
- No source maps in dist/ (SOURCEMAPS=1 node scripts/build.mjs for a debugging build).
- While Lean downloads, a bar under the editor (not over it) shows size and time left; typing works and
  is checked once Lean is up. Measured cold first level (live, ~12 MB/s): 60 s before the light tutorial.
- Gym drafts that are not ready live in drafts/ (gitignored): the mock exams 995-998 (no problems yet)
  (drafts/failing: there-and-back duplicates gym-var-1.dividing-both-sides; the other 7 are repaired).

## The proof page (Dec 2026)
- Owner wants it quiet (reference: Superhot). On the sheet only statement, proof, goal; proof and goal side by
  side from 940 px of sheet width (container query). "Text"/"Hints" (left) and "Tools" (right) are words at
  the edges: hover peeks, click pins (settings.layout: textPinned, hintsPinned, toolsPinned). Header: level
  arrows and one Menu (web/menu.js; pages add items with setPageMenu). body.is-writing fades header and edges.
  Don't add icons or toolbars back; new actions go into the menu.
- After solving, the conclusion and the proof on paper show right away. The owner tried an "explain it in
  your own words" step and didn't want it: don't add writing prompts.

- Definitions in level text (web/glossary.js): a word naming a definition the player has met is marked
  (dotted underline, first appearance per text); hover or focus shows a card, click opens it in Tools.
  Card text = the **Definition.** paragraph of the introducing level; the words it puts in *italics* are
  the terms (tools/extract.mjs, glossary; first definition to claim a word keeps it; PROSE lists words
  never linked). So italics in a Definition paragraph are only for the term being defined.

## Writing (Dec 2026)
In the voice of *Theorem Proving in Lean 4* and *Functional Programming in Lean*, but short.
- State general facts and definitions: "Lines above `⊢` are *hypotheses*, and the statement next to `⊢`
  is the *goal*." Never narrate the level ("here", "in this level", "which is exactly what the goal
  asks for") and never steer toward the answer.
- Full, plain sentences, few of them: one short paragraph and at most one example per intro. No clipped
  fragments, no metaphors, no lecturing.
- A new term in italics once, defined in plain words, then always the same word (*hypothesis*, never
  "assumption" or "given").
- Examples use other names than the level, so the intro never contains the proof.
- Conclusion: one sentence adding a fact (a name for what was done, a second way); not a recap.
- Hints may be terse questions; the last hidden hint may give the line.

## Content direction (Dec 2026)
- More proofs, and the same concept in changed contexts, so that it has to be recognised: 89-gym-images (20,
  abstract) and 990-gym-var-5 (24: four ideas in six contexts each, most without a visible function).
  No true/false problems.
- Sources: Newstead is CC BY-SA (adapt with attribution). Johnson's "Learning to Think Like a Mathematician"
  (21-127, Fall 2026) has no open licence: use it for scope only, never copy text or exercises.

## Open problem: automation shortcuts (to read about; Dec 2026)
- A level whose point is an idea can fall to one decision procedure (`omega`, `decide`,
  `interval_cases` + `simp_all`, `norm_num`, `tauto`, `linarith`), which teaches nothing. Example fixed:
  gym-var-5.a-cipher, where `omega` proved injectivity by calculating, though the point is that it
  follows from having an inverse. Now the inverse is a hypothesis and those tactics are disabled.
- The owner wants this read about and thought through before changing many levels. Leads:
  - lean4game's DisabledTactic / OnlyTactic per level (what NNG does: almost no automation).
  - Macbeth, The Mechanics of Proof: book-specific weak tactics (addarith, numbers, rel, extra) so
    that automation only calculates and the student does the logic.
  - Massot's Verbose Lean (ITP 2024): tactics at the granularity of paper proofs.
  - Proof Assistants for Teaching: a Survey (arXiv 2505.13472).
- Audit: `node tools/audit-automation.mjs [-j N] [--out f.json] [ids]` tries each level, under its own
  rules, with finishers alone or after intro/constructor/refine/interval_cases (~7 min for all).
  Attempts whose structural step alone solves the level (`constructor`/`rfl` close concrete
  equalities by definition) are not credited to the finisher. First run (Dec 2026): 91/902 levels.
  Fixed: 53 by `disabled_tactics` (mostly `tauto` in the set and function worlds, `norm_num` in
  orders, `simp` in gym-book-3); six concrete power drills in gym-drills restated for a general `a`
  with a congruence hypothesis (a concrete number can always be computed); five logic drills given
  real proofs with `tauto` off; relations.divides, injections.injective, gym-book-3.divisible-by-five.
- Second pass: `tauto`/`constructor`/`rfl` off where they closed a level by definition and the sample
  rewrites (peano.plus-compute, series.empty-sum, inductive-sets.unfolding, functions.preimage,
  equivalence-relations.congruence); two set identities rewritten with `rw` so `simp` is off.
  Now 15/902, all left on purpose: the levels that introduce each finisher (numbers.*,
  propositional.tauto); samples that are `rfl` (functions.comp-assoc, finite-sets.card-explicit,
  inductive-sets.trees); injections.injective (`intro a b h; linarith` is the sample minus `dsimp`);
  and samples that need the same tactic (functions.funext `ring`, inequalities.abs-mul `norm_num`,
  gym-counting.difference-pairs `omega`). `exact rfl` cannot be blocked by tactic rules.

## Look (pixel landscape; Dec 2026)
- web/scene.js: a WebGL2 shader behind every page, drawn at 3 CSS px per art pixel with 8-colour ramps
  and Bayer dithering. setPlace picks the landscape (home valley with a cottage, map pine hills, gym
  mountains, lesson lake); day or night follows the theme. Small moving things: birds, smoke,
  fireflies, a shooting star, a boat. It must not stop the page: createScene is wrapped in try/catch.
- Panels are wooden frames (border-image `--frame`), corners are stepped clip-paths, `--radius: 0`.
  Fonts are system stacks (as the Lean books use). The top bar's lettering is cream outlined in wood.
- web/banner.js + banner-scenes.js: a world's panel banner, a small scene of its idea (dominoes for
  induction, a clock tower for modular arithmetic, ...). web/world-icons.js: the same objects as
  10x10 pictures on the map's signs and the gym's topic tiles.
- Home is a title screen over the landscape; the gym leads with a practice card (random problem,
  weakest topic) and topic tiles.

## Players' proofs (Dec 2026)
- web/collect.js POSTs to /api/proofs (worker/index.js) every solved proof, and a level's unfinished
  text after 60 s without edits or on leaving the level/page. Anonymous random player id; stored once
  per player, level, kind and text in D1 table `proofs` (worker/schema.sql). On by default with a
  first-visit notice; Settings > Privacy > "Share my proofs" turns it off (settings.shareProofs).
- Read them: `node tools/proofs.mjs` (summary), `node tools/proofs.mjs <level>`, `--html out.html`,
  `--since=7d`, `--local` (wrangler dev's database). Uses the local wrangler login.

## Assumptions in the goal (Dec 2026)
- From tutorial.intro-many on, level statements keep only the objects (types, relations, functions,
  sets) as binders; the hypotheses are in the goal as `→`/`∀`, so the player reads the statement and
  introduces them. tools/goal-form.mjs [--write] [ids] does the rewrite: it adds `intro …` (with the
  old names, so the rest of the proof is unchanged) plus hints, and `goal_form: intro …` in the front
  matter. web/views/level.js puts that line in front of a proof saved before the change (once, marked
  `formed` in the progress entry). Binders after a hypothesis that are implicit or instances are
  skipped (callers of provided theorems would break).
- GameKit hint matching: a pattern variable applied to non-variables (`?a (i + k)` after
  `intro a`) defeats unification, so when the targets don't unify directly the matcher first gives
  the pattern's variables the player's locals (backtracking), then compares targets.

## Telemetry (Dec 2026)
- web/telemetry.js batches events to POST /api/events (worker/index.js, D1 table `events`): session
  (browser, OS, screen, page timings), view, visit (a stay on a level: active time, edits, checks, checks
  with errors, top first errors, hints, solved), solved (active time over all visits until then, kept
  per level in localStorage `<prefix>:level-totals`), hint, lean (start time and bytes, restarts,
  failures), leanlog (worrying worker lines), error (uncaught errors), setting. Same anonymous player id
  and same switch (settings.shareProofs) as the proofs; country only on session rows.
- Hooks: views/level.js onVerdict -> noteCheck, the hint button -> noteHint, lean.js onLog -> noteLeanLog.
- Read: `node tools/telemetry.mjs` (report, default last 30 days), `<level> …` (detail), `--since=7d`,
  `--out report.md`, `--json events.json`, `--local`.
- New tables need `npx wrangler d1 execute <db> --remote --file=worker/schema.sql` (IF NOT EXISTS).
- Every check is a `check` event (whole proof or code, verdict, each message with line/col; deduped, at most 300 a visit); hints carry the proof then, the cursor line/col or typewriter step, the step's line and the hint text. `tools/telemetry.mjs <level>` prints them.
