Casts a subtraction in `ℕ`, which is truncated, to a true subtraction when `m ≤ n`.

## Usage
```
Nat.cast_sub : m ≤ n → ((n - m : ℕ) : R) = n - m
rw [Nat.cast_sub h]
rw [Nat.cast_sub (by omega)]
```
