Like `linarith`, but it may also multiply facts together.

Use it for inequalities with products or squares. Help it with the key square.

## Example
The trick on paper is $(x - y)^2 \ge 0$, so hand it over:
```example
x y : ℝ
⊢ 2 * x * y ≤ x ^ 2 + y ^ 2
---
nlinarith [sq_nonneg (x - y)]
---
done
```

## Notes
- If it fails, find the proof on paper and put the facts it uses in the brackets.
- Useful facts: `sq_nonneg a : 0 ≤ a ^ 2` and `mul_pos ha hb : 0 < a * b`.
- It is slow. If `linarith` works, use that.
