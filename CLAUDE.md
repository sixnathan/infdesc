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
  then `EXTRA_ROOTS=... node scripts/mathlib/pack.mjs --target=GameKit,<tier-2 imports, comma-separated> --out=$HOME/Desktop/school/infdesc/build/packs`
  then here `node scripts/publish-packs.mjs` and commit packs.lock.json. CI fails if lean/
  changed without new packs.
- Import tiers: tier 1 = content/00-tutorial/world.yaml imports (logic worlds); tier 2 =
  content/04-numbers/world.yaml imports (everything else). Every world uses one of the two lists
  exactly, so switching worlds within a tier needs no Lean restart.

## Layout
- content/NN-world/: world.yaml, one .lean file per level (front matter in a /-! --- -/ block),
  docs/ for inventory items. The world graph follows the book's Preface prerequisite table
  (depends_on = essential, recommends, useful).
- lean/GameKit: rules linter, goal-matched hints, provided theorems. tools/level-doc.mjs builds
  the per-level Lean document the browser runs.
- web/: frontend. runtime/: LeanServer (wasm Lean in a worker). scripts/: build, serve, packs.
- Local checks: tools/check-native.sh (native Lean against leaninbrowser's Mathlib checkout),
  `node tools/check-content.mjs [-j N] [ids…]`, `npm run serve` (port 8788).

## Owner's rules
- Don't write a README or user-facing docs; the owner writes those.
- Never commit tokens, .env files or the owner's email; run a secrets `git grep` before commits.
- Content is from Clive Newstead's *An Infinite Descent into Pure Mathematics*, CC BY-SA 4.0
  (this repo uses the same licence).
- Known open issues: Safari/WebKit aborts on proofs using `have` (upstream wasm issue);
  `push_neg` is deprecated in this Mathlib, the game teaches `push Not`.
