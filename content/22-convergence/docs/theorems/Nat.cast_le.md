Casting natural numbers into the reals preserves `≤`.

## Usage
```
Nat.cast_le : (m : ℝ) ≤ (n : ℝ) ↔ m ≤ n
have h : (N : ℝ) ≤ n := Nat.cast_le.mpr hn    -- hn : N ≤ n
```
