Takes a hypothesis apart into its pieces, following a pattern.

## Usage

```
obtain ⟨hp, hq⟩ := h        -- h : p ∧ q   gives hp : p and hq : q
obtain hp | hq := h         -- h : p ∨ q   gives two goals, one with hp : p, one with hq : q
obtain ⟨x, hx⟩ := h         -- h : ∃ x, P x   gives a witness x and hx : P x
```

Patterns can be nested: `obtain ⟨hp, hq | hr⟩ := h` for `h : p ∧ (q ∨ r)`, or
`obtain ⟨x, hx1, hx2⟩ := h` for `h : ∃ x, P x ∧ Q x`.

The right-hand side may be any proof, not only a hypothesis name: `obtain ⟨hp, hq⟩ := h a`.

## Notes

`obtain pat := h` is the same as `rcases h with pat`. Type `⟨ ⟩` as `\<` and `\>`.
