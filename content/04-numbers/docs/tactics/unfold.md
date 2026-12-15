Replaces a name by its definition.

Use it when you want to see what a word like `Odd` means.

## Example
```example
n : ℕ
h : Odd n
⊢ Odd (n + 2)
---
unfold Odd at h
---
h : ∃ k, n = 2 * k + 1
⊢ Odd (n + 2)
```

## Other forms
```
-- in the goal
unfold Odd
-- in h and the goal (type \|- for ⊢)
unfold Odd at h ⊢
```
