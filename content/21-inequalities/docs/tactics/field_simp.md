Clears fractions by multiplying through by the denominators.

Use it for equations with `/`, usually followed by `ring`. Lean must know that the denominators aren't zero.

## Example
```example
x : ℝ
hx : x ≠ 0
⊢ (x - 1) ^ 2 / x = x - 2 + 1 / x
---
field_simp
ring
---
done
```

## Other forms
```
-- in the hypothesis h
field_simp at h
```

## Notes
- It uses hypotheses like `hx : x ≠ 0` or `hx : 0 < x`.
- If a fraction is left over, first prove that its denominator isn't zero: `have hx : x ≠ 0 := by …`.
