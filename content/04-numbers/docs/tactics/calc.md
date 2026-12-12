Proves a goal by a chain of equalities and inequalities, each step with its own proof.

## Usage
```
calc a = b := by ring
  _ = c := by rw [h]
  _ ≤ d := by linarith
```

## Notes
- `_` is the previous right-hand side. This chain proves `a ≤ d`.
- `<` with `≤` gives `<`. Steps with `=` keep the others' relation.
- Indent the steps after the first consistently.
