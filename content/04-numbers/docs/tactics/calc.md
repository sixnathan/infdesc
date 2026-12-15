Proves something by a chain of steps, each with its own reason, as on paper.

## Example
```example
a b c : ℝ
h₁ : a = b + 1
h₂ : b + 1 ≤ c
⊢ a ≤ c
---
calc a = b + 1 := h₁
  _ ≤ c := h₂
---
done
```
`_` stands for the right side of the line above. The reason comes after `:=`.

## Other forms
```
-- prove a step with a tactic
calc (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
  _ ≤ c := by linarith
```

## Notes
- The chain must start and end with the two sides of the goal.
- You can mix `=`, `≤` and `<`. One `<` makes the result `<`.
- Line up the `_`s.
