Proves linear equalities and inequalities that follow from the hypotheses.

## Usage

```
linarith
linarith [h1, sq_nonneg x]     -- with extra facts
```

## Example

```
example (x y : ℚ) (h1 : x < y) (h2 : 2 * y ≤ 6) : x < 3 := by linarith
```

## Notes

- Finds a combination of hypotheses (added and multiplied by positive constants) giving the
  goal. Also proves `False` from contradictory hypotheses.
- Non-linear terms such as `x * y` or `x ^ 2` are treated as opaque unknowns.
- Works over ordered fields like `ℚ` and `ℝ`, and also over `ℕ` and `ℤ`.
