Proves that an expression is positive, non-negative or non-zero from its shape.

Use it for goals `0 < e`, `0 ≤ e` or `e ≠ 0`.

## Example
```example
x : ℝ
⊢ 0 < x ^ 2 + 1
---
positivity
---
done
```

## Notes
- It knows that squares are `≥ 0`, and that sums and products of positive things are positive.
- It can use `hx : 0 < x`, but not `h : x > 1`. Use `linarith` there.
- It can't handle `x - y`.
