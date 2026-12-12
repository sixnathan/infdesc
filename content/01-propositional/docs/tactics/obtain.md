Takes a hypothesis apart into its pieces, following a pattern.

## Usage
```
obtain ⟨hp, hq⟩ := h         -- h : p ∧ q
obtain hp | hq := h          -- h : p ∨ q, one goal per case
obtain ⟨x, hx⟩ := h          -- h : ∃ x, P x
obtain ⟨hp, hq | hr⟩ := h    -- nested, h : p ∧ (q ∨ r)
```
Type `\<` `\>` for ⟨ ⟩.

## Notes
- The right side may be any proof, as in `obtain ⟨hp, hq⟩ := h a`.
- `obtain pat := h` is the same as `rcases h with pat`.
