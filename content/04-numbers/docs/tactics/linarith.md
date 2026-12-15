Proves an inequality or equation by adding up the hypotheses you have.

Use it when the goal follows by adding hypotheses and multiplying them by numbers.

## Example
```example
x y : ℝ
h₁ : x < y
h₂ : y < 3
⊢ x + y < 6
---
linarith
---
done
```
It finds the combination itself.

## Other forms
```
-- give it extra facts to use
linarith [sq_nonneg x]
```

## Notes
- It treats `x * y` and `x ^ 2` as unknowns and can't multiply hypotheses. Try `nlinarith` for that.
- It also proves `False` from hypotheses that contradict each other.
