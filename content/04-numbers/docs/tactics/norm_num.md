Evaluates and proves arithmetic statements about specific numbers, in any number system.

## Usage
```
norm_num
norm_num at h
```

## Example
```
example : (2 : ℝ) ^ 10 > 1000 := by norm_num
example : ¬ (7 : ℤ) ∣ 100 := by norm_num
```

## Notes
- Simplifies arithmetic around variables but does no algebra with them. Use `ring` or `linarith`.
