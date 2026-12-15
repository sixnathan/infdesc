Proves statements about whole numbers that need only adding and comparing.

Use it in `ℕ` or `ℤ` with `+`, `-`, `<`, `≤`, `=`, and multiplying or dividing by specific numbers.

## Example
An even number is never odd:
```example
x y : ℤ
h : 2 * x + 1 = 2 * y
⊢ False
---
omega
---
done
```

## Notes
- It uses your hypotheses by itself.
- It treats `x * y` and `x ^ 2` as unknowns.
- It doesn't work in `ℚ` or `ℝ`. Use `linarith` there.
- It handles `∣` and `%` by specific numbers, and `∧ ∨ ¬ →`.
