Every number other than `1` has a prime factor.

## Usage
```
Nat.exists_prime_and_dvd : n ≠ 1 → ∃ p, Nat.Prime p ∧ p ∣ n
obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
```
