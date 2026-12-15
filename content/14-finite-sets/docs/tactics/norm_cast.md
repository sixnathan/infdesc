Removes casts: turns a statement about `↑a` in `ℤ` or `ℝ` into one about `a` in `ℕ`.

Use it when the arrows `↑` are in the way.

## Example
```example
a b c : ℕ
⊢ (a : ℤ) + (b : ℤ) ≤ (c : ℤ)
---
norm_cast
---
⊢ a + b ≤ c
```

## Other forms
```
-- in the hypothesis h
norm_cast at h
```

## Notes
- `push_cast` goes the other way.
