Takes a hypothesis apart and names the pieces.

Use it when you *have* an "and", "or" or "there exists". The pattern matches the shape.

## Example
An "and" gives both parts. Type `\<` and `\>` for ⟨ ⟩.
```example
p q : Prop
h : p ∧ q
⊢ q
---
obtain ⟨hp, hq⟩ := h
---
hp : p
hq : q
⊢ q
```
A "there exists" gives the element and what is known about it.
```example
P : ℕ → Prop
h : ∃ n, P n
⊢ ∃ k, P k
---
obtain ⟨n, hn⟩ := h
---
n : ℕ
hn : P n
⊢ ∃ k, P k
```
An "or" gives two cases.
```example
p q : Prop
h : p ∨ q
⊢ q ∨ p
---
obtain hp | hq := h
---
hp : p
⊢ q ∨ p

hq : q
⊢ q ∨ p
```

## Notes
- Patterns nest: `⟨hp, hq | hr⟩` fits `p ∧ (q ∨ r)`.
- The right side can be any proof, as in `obtain ⟨x, hx⟩ := h 3`.
