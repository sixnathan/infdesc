Euclid's lemma: a prime dividing a product divides a factor.

## Usage
```
Nat.Prime.dvd_mul hp : p ∣ m * n ↔ p ∣ m ∨ p ∣ n
rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h2
```
