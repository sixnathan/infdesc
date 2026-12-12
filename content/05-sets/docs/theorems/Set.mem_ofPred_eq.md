Membership in a set-builder set is having the property.

## Usage
```
Set.mem_ofPred_eq : (a ∈ {x | p x}) = p a
rw [Set.mem_ofPred_eq] at h ⊢
simp only [Set.mem_ofPred_eq]
```

## Notes
- The sides are equal by definition, so `exact`, `intro` and `obtain` see through it. Rewriting makes the goal easier to read.
