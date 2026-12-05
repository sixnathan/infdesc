`times m n`: multiplication on `ℕ`, defined by recursion on `n` using `plus`.

    times m 0       = 0
    times m (n + 1) = plus (times m n) m

Rewrite with `times_zero` and `times_succ`. It is Lean's `*` (theorem `times_eq_mul`).
