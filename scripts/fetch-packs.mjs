// Downloads the library packs pinned in packs.lock.json into build/packs and verifies each file.
// Fails if the GameKit sources changed since the packs were built: rebuild them, then run
// scripts/publish-packs.mjs.
import { mkdir, readFile, writeFile } from 'node:fs/promises';
import path from 'node:path';
import { LOCK, REPO, ROOT, gamekitHash, sha256 } from './packs-lock.mjs';

const lock = JSON.parse(await readFile(LOCK, 'utf8'));
if (lock.gamekit !== gamekitHash()) {
	console.error('lean/ changed since the packs were built: rebuild them and run node scripts/publish-packs.mjs');
	process.exit(1);
}
const out = path.join(ROOT, 'build', 'packs');
await mkdir(out, { recursive: true });

async function ensure(name, { bytes, sha256: want }) {
	const target = path.join(out, name);
	try {
		const have = await readFile(target);
		if (have.length === bytes && sha256(have) === want) return 'cached';
	} catch {}
	for (let attempt = 1; ; attempt++) {
		try {
			const res = await fetch(`https://github.com/${REPO}/releases/download/${lock.tag}/${name}`);
			if (!res.ok) throw new Error(`HTTP ${res.status}`);
			const data = Buffer.from(await res.arrayBuffer());
			if (data.length !== bytes || sha256(data) !== want) throw new Error('size or hash mismatch');
			await writeFile(target, data);
			return 'downloaded';
		} catch (e) {
			if (attempt === 3) throw new Error(`${name}: ${e.message}`);
		}
	}
}

const queue = Object.entries(lock.files);
const counts = { cached: 0, downloaded: 0 };
await Promise.all(
	Array.from({ length: 8 }, async () => {
		while (queue.length) {
			const [name, pin] = queue.shift();
			counts[await ensure(name, pin)]++;
		}
	})
);
console.log(`${lock.tag}: ${counts.downloaded} downloaded, ${counts.cached} cached`);
