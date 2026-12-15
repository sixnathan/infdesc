To prove `p ∨ q`, chooses to prove the right side, `q`.

## Example
```example
p q : Prop
hq : q
⊢ p ∨ q
---
right
---
⊢ q
```

## Notes
- Pick the side you can actually prove. If it depends on the case, split into cases first.
- `left` picks the other side.
