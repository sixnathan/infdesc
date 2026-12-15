Proves two sets equal by showing that they have the same elements.

It is the Lean form of "let `x` be arbitrary; we show `x ∈ A` if and only if `x ∈ B`".

## Example
```example
A B : Set ℕ
⊢ A ∩ B = B ∩ A
---
ext x
---
x : ℕ
⊢ x ∈ A ∩ B ↔ x ∈ B ∩ A
```
Often `constructor` comes next.

## Other forms
```
-- sets of pairs
ext ⟨a, b⟩
```

## Notes
- It also proves two functions equal, by comparing their values.
- Always give a name. Plain `ext` makes one up that you can't type.
