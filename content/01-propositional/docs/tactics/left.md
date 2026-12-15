To prove `p ∨ q`, chooses to prove the left side, `p`.

## Example
```example
p q : Prop
hp : p
⊢ p ∨ q
---
left
---
⊢ p
```

## Notes
- Pick the side you can actually prove. If it depends on the case, split into cases first.
- `right` picks the other side.
