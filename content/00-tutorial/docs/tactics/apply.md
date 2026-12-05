Works backwards from the goal through an implication.

If `h : P → Q` and the goal is `Q`, then `apply h` changes the goal to `P`. With more premises,
`h : P₁ → P₂ → Q`, it leaves one goal for each of `P₁` and `P₂`.

```lean
-- h : P → Q
-- ⊢ Q
apply h
-- ⊢ P
```
