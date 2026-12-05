// Publishes the library packs in build/packs (or --packs=DIR) as a GitHub release and writes
// packs.lock.json. Run locally after rebuilding the packs; needs the gh CLI, signed in.
// The release tag is named after the content, so publishing the same packs twice is a no-op.
// Usage: node scripts/publish-packs.mjs [--packs=DIR]
import { execFileSync } from 'node:child_process';
import { readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { LOCK, REPO, ROOT, gamekitHash, sha256 } from './packs-lock.mjs';

const dir = path.resolve(ROOT, process.argv.find((a) => a.startsWith('--packs='))?.split('=')[1] ?? 'build/packs');
const names = readdirSync(dir).filter((n) => n === 'library.json' || /^lib-[0-9a-f]+\.pack\.gz$/.test(n)).sort();
if (!names.includes('library.json')) throw new Error(`${dir}/library.json missing`);

const files = {};
for (const n of names) files[n] = { bytes: statSync(path.join(dir, n)).size, sha256: sha256(readFileSync(path.join(dir, n))) };
const tag = `packs-${sha256(JSON.stringify(files)).slice(0, 12)}`;
const gh = (...args) => execFileSync('gh', args, { encoding: 'utf8', stdio: ['ignore', 'pipe', 'inherit'] });

let have = new Set();
try {
	have = new Set(JSON.parse(gh('release', 'view', tag, '--repo', REPO, '--json', 'assets')).assets.map((a) => a.name));
} catch {
	gh('release', 'create', tag, '--repo', REPO, '--title', tag, '--notes', 'Library packs for the site build (see packs.lock.json).', '--latest=false');
}
const missing = names.filter((n) => !have.has(n));
for (let i = 0; i < missing.length; i += 10) {
	gh('release', 'upload', tag, '--repo', REPO, ...missing.slice(i, i + 10).map((n) => path.join(dir, n)));
	console.log(`uploaded ${Math.min(i + 10, missing.length)}/${missing.length}`);
}
writeFileSync(LOCK, `${JSON.stringify({ tag, gamekit: gamekitHash(), files }, null, '\t')}\n`);
const total = Object.values(files).reduce((s, f) => s + f.bytes, 0);
console.log(`${tag}: ${names.length} files, ${(total / 1e6).toFixed(0)} MB; wrote packs.lock.json`);
