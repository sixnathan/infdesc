Assumes the hypothesis of a "→", or takes an arbitrary element for a "∀".

It is the Lean form of "suppose `P`" and "let `x` be arbitrary". You choose the name.

## Example
```example
P Q : Prop
⊢ P → Q
---
intro hp
---
hp : P
⊢ Q
```
```example
⊢ ∀ (n : ℕ), 0 ≤ n
---
intro n
---
n : ℕ
⊢ 0 ≤ n
```

## Other forms
```
-- several at once
intro x y h
```

## Notes
- It also works on `¬P`, which means `P → False`, and on `A ⊆ B`.
