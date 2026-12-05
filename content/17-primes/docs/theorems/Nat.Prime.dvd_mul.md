`Nat.Prime.dvd_mul hp : p ∣ m * n ↔ p ∣ m ∨ p ∣ n`: Euclid's lemma.

Typical use: `rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h2`.
