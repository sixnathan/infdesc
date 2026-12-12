`p` is prime when `p ≥ 2` and no smaller number except `1` divides it.

## Usage
```
Nat.prime_def_lt : Nat.Prime p ↔ 2 ≤ p ∧ ∀ m < p, m ∣ p → m = 1
rw [Nat.prime_def_lt]
```

## Notes
- For a specific number, follow with `interval_cases` over the candidates.
