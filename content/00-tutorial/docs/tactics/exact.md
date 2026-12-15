Closes the goal by giving a proof of exactly that goal.

Use it when you already have what you need, or can build it in one step.

## Example
Apply a hypothesis to another like a function: `h hp` is a proof of `Q`.
```example
P Q : Prop
hp : P
h : P → Q
⊢ Q
---
exact h hp
---
done
```

## Other forms
```
-- the goal is literally the hypothesis hp
exact hp
-- for h : ∀ x, P x, the proof of P 3
exact h 3
-- for a goal P ∧ Q
exact ⟨hp, hq⟩
```

## Notes
- "type mismatch" shows what you gave and what was wanted.
