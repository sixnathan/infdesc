Squares are non-negative: `sq_nonneg a : 0 ≤ a ^ 2`.

## Usage
```
theorem sq_nonneg (a : α) : 0 ≤ a ^ 2
```

## Example
```
example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]
```

## Notes
- Holds in any ordered ring, such as `ℤ`, `ℚ` and `ℝ`.
