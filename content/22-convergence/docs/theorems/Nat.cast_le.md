`Nat.cast_le : (m : ℝ) ≤ (n : ℝ) ↔ m ≤ n` — casting natural numbers into the reals preserves `≤`.

Typical use: `have h : (N : ℝ) ≤ n := Nat.cast_le.mpr hn` for `hn : N ≤ n` (or `n ≥ N`).
