Proves `0 < e`, `0 ≤ e` or `e ≠ 0` from the shape of the expression `e`.

## Usage
```
positivity
```

## Notes
- Squares and absolute values are non-negative. Sums and products of positive terms are positive.
- Ignores hypotheses like `h : x > 1`, except for the sign of a variable. Use `linarith` there.
