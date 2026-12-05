Squares are non-negative: `sq_nonneg a : 0 ≤ a ^ 2`.

## Statement

```
theorem sq_nonneg (a : α) : 0 ≤ a ^ 2
```

for `a` in any ordered ring, such as `ℤ`, `ℚ`, `ℝ`.

## Example

```
example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]
```
