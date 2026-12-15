Moves a "not" inwards, so that `¬` stands only in front of simple statements.

Write `push Not`. Use it when you meet `¬` in front of ∀, ∃, ∧, ∨ or →.

## Example
```example
P : ℕ → Prop
⊢ ¬∀ (n : ℕ), P n → n < 10
---
push Not
---
⊢ ∃ n, P n ∧ 10 ≤ n
```

## Other forms
```
-- in the hypothesis h
push Not at h
```

## The rules it uses
| before | after |
|---|---|
| `¬¬p` | `p` |
| `¬(p ∧ q)` | `p → ¬q` |
| `¬(p ∨ q)` | `¬p ∧ ¬q` |
| `¬(p → q)` | `p ∧ ¬q` |
| `¬ ∀ x, P x` | `∃ x, ¬ P x` |
| `¬ ∃ x, P x` | `∀ x, ¬ P x` |
| `¬ a < b` | `b ≤ a` |
