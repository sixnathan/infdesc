Assumes the hypothesis of an implication (or names a variable of a "for all").

When the goal is `P → Q`, `intro h` adds `h : P` to the hypotheses and leaves `Q` as the goal.
When the goal is `∀ x, P x`, `intro x` introduces an arbitrary `x` and leaves `P x`.

```lean
-- ⊢ P → Q
intro hp
-- hp : P
-- ⊢ Q
```

`intro a b c` introduces several at once.
