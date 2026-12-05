Closes the goal with a proof of exactly that goal.

`exact e` finishes the current goal when the term `e` proves it, up to unfolding definitions.

```lean
-- hp : P
-- ⊢ P
exact hp
```

`e` can be any proof term, for example `exact h hp` when `h : P → Q` and `hp : P` prove `Q`.
