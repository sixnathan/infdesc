Like `exact`, but ignores the difference between `n` in `ℕ` and the same `n` in `ℤ` or `ℝ`.

Use it when `h` says what you need, but about a different kind of number.

## Example
```example
m n : ℕ
h : m + 1 < n
⊢ (m : ℤ) + 1 < (n : ℤ)
---
exact_mod_cast h
---
done
```

## Notes
- Lean writes such a converted number as `↑m`, called a cast.
- If it fails, the two statements differ by more than casts.
