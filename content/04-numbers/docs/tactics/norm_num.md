Does arithmetic with specific numbers.

## Example
```example
⊢ (2 : ℝ) ^ 10 > 1000
---
norm_num
---
done
```

## Other forms
```
-- simplify the numbers in h
norm_num at h
```

## Notes
- It works in `ℕ`, `ℤ`, `ℚ` and `ℝ`, and knows `<`, `≤`, `∣` and powers.
- It doesn't do algebra with variables. Use `ring` or `linarith`.
