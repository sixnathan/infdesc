Double negation: `not_not : ¬¬p ↔ p`.

## Statement

```
theorem not_not : ¬¬p ↔ p
```

## Example

```
example (p : Prop) (h : ¬¬p) : p := by
  rw [not_not] at h
  exact h
```

This relies on the law of excluded middle.
