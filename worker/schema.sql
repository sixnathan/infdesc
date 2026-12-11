-- Cloud backup of progress (see worker/index.js). Apply with:
--   npx wrangler d1 execute infdesc-progress --remote --file=worker/schema.sql
CREATE TABLE IF NOT EXISTS progress (
	id TEXT PRIMARY KEY, -- SHA-256 of the player's code
	rev INTEGER NOT NULL,
	data TEXT NOT NULL, -- the progress JSON
	updated INTEGER NOT NULL -- ms since epoch
);
