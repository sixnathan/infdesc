`∀ x, P x` ("for all x, P x"): `P x` holds for every `x`.

Type `\forall` or `\all` for ∀.

## Usage
```
intro x           -- prove ∀ x, P x: let x be arbitrary
exact h a         -- use h : ∀ x, P x: h a proves P a
specialize h a    -- or turn h itself into P a
```

## Notes
- With a type, `∀ n : ℕ, P n`. Several variables, `∀ x y, R x y`.
- An implication `p → q` is a special case: both are proved with `intro` and used by application.
