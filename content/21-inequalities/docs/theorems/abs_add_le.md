`abs_add_le a b : |a + b| ≤ |a| + |b|` — the triangle inequality.

Typical use: `have tri := abs_add_le (a n - L) (b n - M)` and then `linarith`. To bound `|x + y|` you often first rewrite the expression into the form `|p + q|` with a `have key : ... = ... := by ring` and `rw [key]`.
