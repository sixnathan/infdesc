`max_le_iff : max a b ≤ c ↔ a ≤ c ∧ b ≤ c` — being above a maximum means being above both.

For `hn : n ≥ max N₁ N₂`, use `rw [ge_iff_le, max_le_iff] at hn` to get `hn : N₁ ≤ n ∧ N₂ ≤ n`, then `hn.1` and `hn.2`.
