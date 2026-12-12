Multiplying by `a` and then dividing by `a` cancels.

## Usage
```
mul_div_cancel_left₀ : a ≠ 0 → a * b / a = b
```

## Notes
- With `rw`, the hypothesis `a ≠ 0` is left as a goal at the end.
