// Shared by publish-packs.mjs and fetch-packs.mjs.
// The library packs (wasm .olean files for GameKit and the Mathlib modules the worlds import) are
// built outside CI, with leaninbrowser's scripts/mathlib tooling, and published as assets of a
// GitHub release. packs.lock.json pins that release: every file's size and sha256, and a hash of
// the GameKit sources they were compiled from, so a GameKit change without new packs is caught.
import { createHash } from 'node:crypto';
import { readdirSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

export const ROOT = path.dirname(path.dirname(fileURLToPath(import.meta.url)));
export const LOCK = path.join(ROOT, 'packs.lock.json');
export const REPO = 'sixnathan/infdesc';

export const sha256 = (bytes) => createHash('sha256').update(bytes).digest('hex');

// Hash of every .lean file under lean/, by relative path and content.
export function gamekitHash() {
	const dir = path.join(ROOT, 'lean');
	const files = readdirSync(dir, { recursive: true })
		.filter((f) => f.endsWith('.lean'))
		.map((f) => f.split(path.sep).join('/'))
		.sort();
	const h = createHash('sha256');
	for (const f of files) h.update(`${f}\0`).update(readFileSync(path.join(dir, f))).update('\0');
	return h.digest('hex');
}
