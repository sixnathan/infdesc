Like `exact`, but the term may contain holes `?_`, each of which becomes a new goal.

## Usage

```
refine ⟨a, ha, ?_⟩          -- on ∃ x, P x ∧ Q x : witness a, first part ha, second part left as a goal
refine ⟨?_, ?_⟩             -- like constructor
```

## Example (unique existence)

```
example (α : Type) (P : α → Prop) (h : ∀ x y, P x → P y → x = y) (a : α) (ha : P a) :
    ∃ x, P x ∧ ∀ y, P y → y = x := by
  refine ⟨a, ha, ?_⟩
  intro y hy
  exact h y a hy ha
```

## Notes

Holes are filled in the order they appear.
