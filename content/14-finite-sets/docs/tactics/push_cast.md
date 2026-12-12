Pushes casts inwards: `↑(a + b)` becomes `↑a + ↑b`, and `↑(a * b)` becomes `↑a * ↑b`.

## Usage

```
push_cast        -- in the goal
push_cast at h   -- in hypothesis h
```

## Notes

- The opposite of `norm_cast`. Use it to work in `ℤ` with `ring` or `linarith`.
- `↑(a - b)` is pushed inwards only when Lean knows `b ≤ a`.
