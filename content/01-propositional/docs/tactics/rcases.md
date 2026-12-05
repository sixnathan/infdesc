Takes a hypothesis apart by cases, following a pattern.

## Usage

```
rcases h with hp | hq       -- h : p ∨ q : two goals, one with hp : p and one with hq : q
rcases h with ⟨hp, hq⟩      -- h : p ∧ q : one goal with hp : p and hq : q
rcases h with ⟨x, hx⟩       -- h : ∃ x, P x
```

Patterns nest: `rcases h with ⟨hp, hq⟩ | hr` for `h : (p ∧ q) ∨ r`.

## Example (proof by cases)

```
example (p q : Prop) (h : p ∨ q) : q ∨ p := by
  rcases h with hp | hq
  · right
    exact hp
  · left
    exact hq
```

## Notes

`rcases h with pat` and `obtain pat := h` do the same thing.
