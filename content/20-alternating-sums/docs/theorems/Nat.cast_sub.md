Casting a subtraction: if `h : m ≤ n` then `((n - m : ℕ) : R) = n - m`.

Truncated subtraction in `ℕ` agrees with real subtraction only when `m ≤ n`, hence the hypothesis.
Usage: `rw [Nat.cast_sub h]` or `rw [Nat.cast_sub (by omega)]`.
