Introduces hypotheses and takes them apart with patterns, in one step.

## Usage

```
rintro h ⟨x, hx⟩            -- intro h, then intro and split an ∃ (or ∧)
rintro (hp | hq)            -- intro an ∨, giving one goal per case
rintro x ⟨hp, hq⟩           -- intro a variable, then split an ∧
```

## Example

```
example (α : Type) (P Q : α → Prop) : (∀ x, P x → Q x) → (∃ x, P x) → ∃ x, Q x := by
  rintro h ⟨x, hx⟩
  use x
  exact h x hx
```

## Notes

`rintro pat` is `intro h` followed by `obtain pat := h`. The patterns are the same as for
`obtain` and `rcases`; put an `|` pattern in parentheses.
