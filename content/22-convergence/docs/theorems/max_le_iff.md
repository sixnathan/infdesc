Being above a maximum means being above both arguments.

## Usage
```
max_le_iff : max a b ≤ c ↔ a ≤ c ∧ b ≤ c
rw [ge_iff_le, max_le_iff] at hn    -- hn : N₁ ≤ n ∧ N₂ ≤ n
```
Then use `hn.1` and `hn.2`.
