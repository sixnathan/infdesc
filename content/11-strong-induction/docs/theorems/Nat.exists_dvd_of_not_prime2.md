A number `n ≥ 2` that is not prime has a divisor strictly between `1` and `n`.

## Usage
```
Nat.exists_dvd_of_not_prime2 : 2 ≤ n → ¬ Nat.Prime n → ∃ m, m ∣ n ∧ 2 ≤ m ∧ m < n
```
