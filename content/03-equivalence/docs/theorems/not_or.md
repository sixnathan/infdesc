De Morgan's law for "or": `not_or : ¬(p ∨ q) ↔ ¬p ∧ ¬q`.

## Statement

```
theorem not_or : ¬(p ∨ q) ↔ ¬p ∧ ¬q
```

## Example

```
example (p q : Prop) (h : ¬(p ∨ q)) : ¬p := by
  rw [not_or] at h
  obtain ⟨hnp, hnq⟩ := h
  exact hnp
```
