Moves casts inwards: `↑(a + b)` becomes `↑a + ↑b`.

Use it so that `ring` or `linarith` can see the parts.

## Example
```example
a b : ℕ
⊢ ((a + b : ℕ) : ℤ) = (b : ℤ) + (a : ℤ)
---
push_cast
---
⊢ ↑a + ↑b = ↑b + ↑a
```
Now `ring` finishes.

## Other forms
```
-- in the hypothesis h
push_cast at h
```

## Notes
- `↑(a - b)` only splits when Lean knows `b ≤ a`.
- `norm_cast` goes the other way.
