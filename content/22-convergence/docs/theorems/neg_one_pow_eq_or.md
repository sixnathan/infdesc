A power of `-1` is `1` or `-1`.

## Usage
```
neg_one_pow_eq_or R n : (-1 : R) ^ n = 1 ∨ (-1 : R) ^ n = -1
rcases neg_one_pow_eq_or ℝ N with hp | hp
```

## Notes
- The ring `R` is an explicit argument.
