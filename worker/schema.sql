-- Cloud backup of progress (see worker/index.js). Apply with:
--   npx wrangler d1 execute infdesc-progress --remote --file=worker/schema.sql
CREATE TABLE IF NOT EXISTS progress (
	id TEXT PRIMARY KEY, -- SHA-256 of the player's code
	rev INTEGER NOT NULL,
	data TEXT NOT NULL, -- the progress JSON
	updated INTEGER NOT NULL -- ms since epoch
);

-- Proofs players write (see web/collect.js): solved proofs and unfinished attempts, under an
-- anonymous random player id. Read them with tools/proofs.mjs.
CREATE TABLE IF NOT EXISTS proofs (
	n INTEGER PRIMARY KEY AUTOINCREMENT,
	player TEXT NOT NULL, -- random id made by the player's browser
	level TEXT NOT NULL,
	kind TEXT NOT NULL, -- solved | attempt
	proof TEXT NOT NULL,
	digest TEXT NOT NULL, -- SHA-256 of the proof, to store each text once per player and level
	at INTEGER NOT NULL, -- ms since epoch
	UNIQUE (player, level, kind, digest)
);
CREATE INDEX IF NOT EXISTS proofs_level ON proofs (level, at);

-- Players' own ratings (1–10, how hard a level was) and notes on solved levels, sent by
-- web/collect.js (anonymous: `player` is a random id made in the browser). One row per player and
-- level, the latest. Read with tools/notes.mjs.
CREATE TABLE IF NOT EXISTS notes (
  player TEXT NOT NULL,
  level  TEXT NOT NULL,
  rating INTEGER,
  notes  TEXT NOT NULL DEFAULT '',
  at     INTEGER NOT NULL,
  PRIMARY KEY (player, level)
);

-- How the game is played (see web/telemetry.js for the kinds of events and their data), under the
-- same anonymous player id. `session` is one page load; `country` is set on `session` rows only.
-- Read with tools/telemetry.mjs.
CREATE TABLE IF NOT EXISTS events (
  n       INTEGER PRIMARY KEY AUTOINCREMENT,
  player  TEXT NOT NULL,
  session TEXT NOT NULL,
  at      INTEGER NOT NULL, -- ms since epoch
  kind    TEXT NOT NULL,
  level   TEXT,
  data    TEXT NOT NULL, -- JSON
  country TEXT
);
CREATE INDEX IF NOT EXISTS events_kind ON events (kind, at);
CREATE INDEX IF NOT EXISTS events_level ON events (level, kind);
