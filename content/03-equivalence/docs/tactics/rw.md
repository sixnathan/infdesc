Rewrites: replaces the left side of an equation by the right side.

Use it when you know `h : a = b` (or `h : p ↔ q`) and see `a` in the goal.

## Example
```example
x y : ℕ
h : x = y + 1
⊢ 2 * x = 2 * y + 2
---
rw [h]
---
⊢ 2 * (y + 1) = 2 * y + 2
```
Then `ring` finishes.

## Other forms
```
-- right to left: b becomes a (type \l for ←)
rw [← h]
-- several, one after the other
rw [h₁, h₂]
-- in the hypothesis h₂ instead of the goal
rw [h] at h₂
```

## Notes
- Square brackets are needed, even for one equation.
- "did not find … pattern" means the left side isn't there. Try `←`, or check the hypothesis.
- It closes the goal by itself if both sides become the same.
