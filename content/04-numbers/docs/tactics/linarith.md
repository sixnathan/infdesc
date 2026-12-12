Proves linear equalities and inequalities that follow from the hypotheses.

## Usage
```
linarith
linarith [h1, sq_nonneg x]     -- with extra facts
```

## Notes
- Adds hypotheses and scales them by positive constants. Also proves `False` from contradictory ones.
- Treats `x * y` or `x ^ 2` as opaque unknowns.
- Works over `ℕ`, `ℤ`, `ℚ` and `ℝ`.
