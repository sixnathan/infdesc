Split into one goal for each value a bounded natural number (or integer) can take.

**Usage.** With `h₁ : 2 ≤ n` and `h₂ : n < 5` in context, `interval_cases n` produces three
goals, with `n` replaced by `2`, `3` and `4`.

It finds the bounds among the hypotheses (for `ℕ` the lower bound `0` is automatic). If it
can't, add them with `have`.

**Tip.** Combine with `<;>` to close every case the same way: `interval_cases n <;> omega`.
