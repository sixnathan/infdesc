The textbook definition of a prime (irreducible) number.

## Usage
```
Nat.prime_def : Nat.Prime p ↔ 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p
rw [Nat.prime_def]
```
