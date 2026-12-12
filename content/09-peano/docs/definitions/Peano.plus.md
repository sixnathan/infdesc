Addition on `ℕ`, defined by recursion on the second argument.

## Usage
```
plus m 0       = m              -- plus_zero
plus m (n + 1) = plus m n + 1   -- plus_succ
```
Compute with `rw [plus_zero]` and `rw [plus_succ]`.

## Notes
- It is Lean's `+`: see `plus_eq_add`.
