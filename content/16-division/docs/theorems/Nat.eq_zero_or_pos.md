Every natural number is zero or positive.

## Usage
```
Nat.eq_zero_or_pos n : n = 0 ∨ 0 < n
rcases Nat.eq_zero_or_pos n with rfl | hn
```
