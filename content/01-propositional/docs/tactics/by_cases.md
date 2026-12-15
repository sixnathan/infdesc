Splits the proof in two: one case where `P` is true, one where it is false.

Use it when the argument depends on whether something holds. You choose the `P`.

## Example
```example
P Q : Prop
h₁ : P → Q
h₂ : ¬P → Q
⊢ Q
---
by_cases h : P
---
h : P
⊢ Q

h : ¬P
⊢ Q
```

## Notes
- This is the law of excluded middle: every proposition is true or false.
- Start each case with `·` (type `\.`).
