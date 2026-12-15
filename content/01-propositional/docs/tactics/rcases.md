Takes a hypothesis apart and names the pieces, the same as `obtain` written the other way round.

Use it when you *have* an "or" (or an "and", or a "there exists").

## Example
```example
p q : Prop
h : p ∨ q
⊢ q ∨ p
---
rcases h with hp | hq
---
hp : p
⊢ q ∨ p

hq : q
⊢ q ∨ p
```

## Other forms
```
-- h : p ∧ q
rcases h with ⟨hp, hq⟩
-- h : ∃ x, P x
rcases h with ⟨x, hx⟩
-- h : (p ∧ q) ∨ r
rcases h with ⟨hp, hq⟩ | hr
```
