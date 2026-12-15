Simplifies the goal with a big collection of standard facts.

Use it to clear away routine things like `x + 0` or `x ∈ {a}`.

## Example
```example
x : ℕ
⊢ x + 0 = x * 1
---
simp
---
done
```
`simp only` uses just the facts you list, as often as it can:
```example
A B : Set ℕ
x : ℕ
⊢ x ∈ A ∩ B
---
simp only [Set.mem_inter_iff]
---
⊢ x ∈ A ∧ x ∈ B
```

## Other forms
```
-- the standard facts, plus h
simp [h]
-- simplify the hypothesis h
simp at h
```

## Notes
- "simp made no progress" means none of its facts applied.
- The result can be hard to predict. In the middle of a proof, prefer `simp only`.
