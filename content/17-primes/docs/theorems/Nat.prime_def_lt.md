`Nat.prime_def_lt : Nat.Prime p ↔ 2 ≤ p ∧ ∀ m < p, m ∣ p → m = 1`: `p` is prime when `p ≥ 2` and no smaller number except `1` divides it.

Use `rw [Nat.prime_def_lt]` to prove a specific number prime, then `interval_cases` over the candidates.
