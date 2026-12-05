`abs_nonneg a : 0 ≤ |a|` — magnitudes are never negative.

Typical use: `have h := abs_nonneg x` before calling `linarith`. `positivity` knows this fact too.
