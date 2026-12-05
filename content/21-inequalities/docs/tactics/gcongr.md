Proves an inequality between two expressions of the same shape by comparing the parts that differ.

`gcongr` looks at a goal such as `x ^ 2 + c ≤ y ^ 2 + c` or `a * b ≤ a' * b'`, recognises the
common pattern, and reduces it to the comparisons of the differing pieces (`x ≤ y`, `a ≤ a'`,
`b ≤ b'`). It closes those using hypotheses when it can, and tries to discharge side conditions
such as `0 ≤ x` automatically (with `positivity`). Anything it cannot close is left to you.

**Examples**

* With `h : x ≤ y` and `hx : 0 ≤ x`, the goal `x ^ 2 + 1 ≤ y ^ 2 + 1` is closed by `gcongr`.
* With `hN : (N : ℝ) ≤ n` and `hε : 0 < ε`, the goal `(N : ℝ) * ε ≤ n * ε` is closed by `gcongr`.
* `gcongr` on `a * c ≤ b * d` may leave `0 ≤ b` as a goal; prove it, e.g. with `linarith`.

**Works for** `+`, `-`, `*`, `/`, powers, sums `∑`, `|·|` in the right argument positions, with
both `≤` and `<`.
