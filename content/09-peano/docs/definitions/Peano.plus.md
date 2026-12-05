`plus m n`: addition on `ℕ`, defined by recursion on `n`.

    plus m 0       = m
    plus m (n + 1) = plus m n + 1

To compute with it, rewrite with `plus_zero` and `plus_succ`. It turns out to be the same as
Lean's `+` (theorem `plus_eq_add`).
