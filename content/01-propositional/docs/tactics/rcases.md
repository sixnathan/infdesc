Takes a hypothesis apart by cases, following a pattern.

## Usage
```
rcases h with hp | hq           -- h : p ∨ q, two goals
rcases h with ⟨hp, hq⟩          -- h : p ∧ q
rcases h with ⟨x, hx⟩           -- h : ∃ x, P x
rcases h with ⟨hp, hq⟩ | hr     -- nested, h : (p ∧ q) ∨ r
```

## Notes
- `rcases h with pat` and `obtain pat := h` do the same thing.
