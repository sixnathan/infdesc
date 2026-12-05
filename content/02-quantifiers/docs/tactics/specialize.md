Replaces a universal (or implication) hypothesis by a particular instance of it.

## Usage

```
specialize h a          -- h : ∀ x, P x    becomes  h : P a
specialize h a ha       -- h : ∀ x, P x → Q x  with ha : P a   becomes  h : Q a
```

## Example

```
example (α : Type) (P Q : α → Prop) (h : ∀ x, P x → Q x) (a : α) (ha : P a) : Q a := by
  specialize h a
  exact h ha
```

## Notes

The general hypothesis is replaced. To keep it, write `have ha' := h a` instead.
