#!/bin/sh
# Checks Lean files natively (fast) against the Mathlib checkout in ../leaninbrowser/build/mathlib,
# with GameKit compiled into build/native. Usage: tools/check-native.sh file.lean...
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
MATHLIB=${MATHLIB:-$ROOT/../leaninbrowser/build/mathlib/mathlib4}
OUT=$ROOT/build/native
mkdir -p "$OUT/GameKit"
LP=$(cd "$MATHLIB" && lake env printenv LEAN_PATH)
export LEAN_PATH="$OUT:$LP"
LEAN="$(cd "$MATHLIB" && elan which lean)"
for m in GameKit/Rules GameKit/Hint GameKit; do
	src="$ROOT/lean/$m.lean"
	if [ ! -f "$OUT/$m.olean" ] || [ "$src" -nt "$OUT/$m.olean" ]; then
		"$LEAN" -R "$ROOT/lean" -o "$OUT/$m.olean" "$src"
	fi
done
status=0
for f in "$@"; do "$LEAN" "$f" || status=1; done
exit $status
