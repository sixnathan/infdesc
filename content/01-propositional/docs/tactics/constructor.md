Splits a goal made of two parts into one goal per part.

Use it when the goal is `p ∧ q` or `p ↔ q`.

## Example
```example
p q : Prop
hp : p
hq : q
⊢ p ∧ q
---
constructor
---
⊢ p

⊢ q
```
Then prove them one at a time. Type `\.` for the `·`:
```
constructor
· exact hp
· exact hq
```

## Notes
- `p ↔ q` splits into `p → q` and `q → p`.
- `exact ⟨hp, hq⟩` does it all in one line.
- To split a hypothesis instead of the goal, use `obtain`.
