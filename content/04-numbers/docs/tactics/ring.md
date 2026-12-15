Proves equations by algebra: expanding brackets, collecting terms, reordering.

Use it when the two sides are equal for *all* values of the variables.

## Example
```example
a b : ℝ
⊢ (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2
---
ring
---
done
```

## When you need a hypothesis
`ring` doesn't look at your hypotheses. Put them in with `rw` first, then finish with `ring`:
```example
x y : ℝ
h : x = y + 1
⊢ x ^ 2 = y ^ 2 + 2 * y + 1
---
rw [h]
ring
---
done
```

## Notes
- If it fails, multiply both sides out on paper: they may not be equal.
- It works in `ℕ`, `ℤ`, `ℚ` and `ℝ`. Take care with `-` in `ℕ`, where `2 - 3 = 0`.
- It proves `=`, not `≤` or `<`. Use `linarith` for those.
- To clear fractions first, use `field_simp`.
