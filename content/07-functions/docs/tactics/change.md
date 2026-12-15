Rewrites the goal as another statement that means the same by definition.

Use it to replace notation by what it stands for.

## Example
Being in the preimage of `B` *means* that `f x` is in `B`:
```example
f : ℕ → ℕ
B : Set ℕ
x : ℕ
⊢ x ∈ f ⁻¹' B
---
change f x ∈ B
---
⊢ f x ∈ B
```

## Other forms
```
-- in the hypothesis h
change f x ∈ B at h
```

## Notes
- If Lean rejects it, the two aren't equal by definition. Use `rw` with a theorem.
