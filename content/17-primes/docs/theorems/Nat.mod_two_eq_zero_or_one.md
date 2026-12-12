Every natural number is even or odd.

## Usage
```
Nat.mod_two_eq_zero_or_one n : n % 2 = 0 ∨ n % 2 = 1
rcases Nat.mod_two_eq_zero_or_one n with h | h
```
