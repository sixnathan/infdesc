Does `intro` and takes the hypothesis apart in the same step.

Use it when you would `intro h` and then immediately `obtain … := h`.

## Example
```example
p q : Prop
⊢ p ∧ q → q
---
rintro ⟨hp, hq⟩
---
hp : p
hq : q
⊢ q
```

## Other forms
```
-- the goal starts (∃ x, P x) → …
rintro ⟨x, hx⟩
-- the goal starts p ∨ q → … ; gives two cases
rintro (hp | hq)
```

## Notes
- Put an "or" pattern in round brackets.
