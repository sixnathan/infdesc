Evaluates and proves arithmetic statements about specific numbers, in any number system.

## Usage

```
norm_num
norm_num at h
```

## Examples

```
example : (2 : ℚ) / 3 + 1 / 6 = 5 / 6 := by norm_num
example : (2 : ℝ) ^ 10 > 1000 := by norm_num
example : ¬ (7 : ℤ) ∣ 100 := by norm_num
```

## Notes

It also simplifies the arithmetic in goals containing variables, but will not do algebra
with them; use `ring` or `linarith` for that.
