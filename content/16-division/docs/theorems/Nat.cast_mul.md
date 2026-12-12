Viewing a natural number in a bigger number system respects multiplication.

## Usage
```
Nat.cast_mul m n : ((m * n : ℕ) : R) = (m : R) * (n : R)
rw [Nat.cast_mul]   -- push ↑ inside a product
```
