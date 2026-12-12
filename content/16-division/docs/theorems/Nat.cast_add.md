Viewing a natural number in a bigger number system, such as ℤ, respects addition.

## Usage
```
Nat.cast_add m n : ((m + n : ℕ) : R) = (m : R) + (n : R)
rw [Nat.cast_add]   -- push ↑ inside a sum
```
