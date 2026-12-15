Works backwards: to prove `Q` when you know `P → Q`, it is enough to prove `P`.

Use it when the end of a hypothesis or theorem matches your goal.

## Example
```example
P Q : Prop
h : P → Q
⊢ Q
---
apply h
---
⊢ P
```

## Notes
- If `h : P₁ → P₂ → Q`, you get two goals, `P₁` and `P₂`.
- It works with theorems by name, such as `apply le_antisymm`.
- If it fails, the end of `h` doesn't match the goal. Compare them symbol by symbol.
