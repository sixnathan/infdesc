Like `exact`, but you may leave holes `?_`, and each hole becomes a goal.

Use it when you know the shape of the proof but not all the parts.

## Example
Give 5 as the witness and leave the two facts about it for later.
```example
⊢ ∃ n : ℕ, n > 3 ∧ n < 10
---
refine ⟨5, ?_, ?_⟩
---
⊢ 5 > 3

⊢ 5 < 10
```

## Notes
- `refine ⟨?_, ?_⟩` is the same as `constructor`.
