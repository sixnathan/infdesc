`a ∣ b` ("a divides b"): `b = a * k` for some `k`.

Type `∣` as `\|` or `\mid`. It is not the ordinary vertical bar `|`.

- **To prove** `a ∣ b`: give the factor with `use k`, then prove `b = a * k`. For specific
  numbers, `decide` or `norm_num`.
- **To use** `h : a ∣ b`: `obtain ⟨k, hk⟩ := h` gives `hk : b = a * k`.

## Example

```
example (a b c : ℤ) (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  use k * l
  rw [hl, hk]
  ring
```
