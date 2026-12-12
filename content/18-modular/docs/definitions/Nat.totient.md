Euler's *totient* `φ n` counts the `k` with `0 ≤ k < n` that are coprime to `n`.

## Usage

```
Nat.totient n          -- written φ n after open scoped Nat
Nat.totient_eq_card_coprime n : φ n = {a ∈ Finset.range n | n.Coprime a}.card
```

Type `\phi` for φ.

## Notes

- Examples: `φ 1 = 1`, `φ 6 = 2`, `φ p = p - 1` for a prime `p`.
- The book counts `1, …, n` instead of `0, …, n - 1`; the answer is the same.
