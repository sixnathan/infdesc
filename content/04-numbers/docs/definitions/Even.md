`Even n`: `n = r + r` for some `r` (that is, `n = 2r`).

In Lean: `Even n` is defined as `∃ r, n = r + r`. This is the same as the book's definition
`n = 2k`, written with an addition. For integers, `Even n` is also equivalent to `2 ∣ n`.

- **To prove** `Even n`: `use r`, then prove `n = r + r`.
- **To use** `h : Even n`: `obtain ⟨r, hr⟩ := h`.
