#!/bin/sh
# Checks Lean files natively (fast) against the Mathlib checkout in ../leaninbrowser/build/mathlib,
# with GameKit compiled into build/native. Usage: tools/check-native.sh file.lean...
# Extra arguments for lean (e.g. --json) can be given in $LEAN_ARGS. With no files it only
# (re)builds GameKit. Every module under lean/GameKit/ is compiled, in
# dependency order; all of them are rebuilt when any GameKit source changed.
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
MATHLIB=${MATHLIB:-$ROOT/../leaninbrowser/build/mathlib/mathlib4}
OUT=$ROOT/build/native
mkdir -p "$OUT/GameKit"
LP=$(cd "$MATHLIB" && lake env printenv LEAN_PATH)
export LEAN_PATH="$OUT:$LP"
LEAN="$(cd "$MATHLIB" && elan which lean)"

# Modules in dependency order: repeatedly take those whose GameKit imports are all placed.
order() {
	pending=$(cd "$ROOT/lean" && find GameKit -name '*.lean' | sed 's/\.lean$//' | sort)
	done_list=""
	while [ -n "$pending" ]; do
		next=""
		progress=0
		for m in $pending; do
			ready=1
			for dep in $(sed -n 's/^import \(GameKit[A-Za-z0-9_.]*\).*/\1/p' "$ROOT/lean/$m.lean" | tr . /); do
				case " $done_list " in *" $dep "*) ;; *) ready=0 ;; esac
			done
			if [ $ready = 1 ]; then done_list="$done_list $m"; progress=1; else next="$next $m"; fi
		done
		[ $progress = 1 ] || { echo "GameKit: import cycle among:$next" >&2; exit 1; }
		pending=$next
	done
	echo $done_list GameKit
}

LOCK="$OUT/.build.lock"
STAMP="$OUT/.stamp"
# Rebuild when the sources' hash differs from the one recorded at the last build (mtimes can be too
# coarse when a source is edited right after a build).
HASH=$(cd "$ROOT/lean" && find GameKit.lean GameKit -name '*.lean' | sort | xargs cat | shasum | cut -d' ' -f1)
stale=1
[ -f "$STAMP" ] && [ "$(cat "$STAMP")" = "$HASH" ] && stale=0
if [ $stale = 1 ]; then
	# Several checks may start at once (tools/check-content.mjs builds first, but be safe).
	while ! mkdir "$LOCK" 2>/dev/null; do sleep 1; done
	trap 'rmdir "$LOCK" 2>/dev/null' EXIT
	for m in $(order); do
		mkdir -p "$OUT/$(dirname "$m")"
		"$LEAN" -R "$ROOT/lean" -o "$OUT/$m.olean" "$ROOT/lean/$m.lean"
	done
	echo "$HASH" >"$STAMP"
	rmdir "$LOCK"
	trap - EXIT
fi
status=0
for f in "$@"; do "$LEAN" $LEAN_ARGS "$f" || status=1; done
exit $status
