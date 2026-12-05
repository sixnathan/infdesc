`Odd n`: `n = 2 * k + 1` for some `k`.

In Lean: `Odd n` is defined as `∃ k, n = 2 * k + 1`.

- **To prove** `Odd n`: `use k`, then prove `n = 2 * k + 1` (often `rw` and `ring`).
- **To use** `h : Odd n`: `obtain ⟨k, hk⟩ := h`.
- `unfold Odd` shows the definition explicitly.

Library facts: `Int.even_or_odd'`, and `Int.not_even_iff_odd : ¬Even n ↔ Odd n`.
