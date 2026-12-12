Removes casts such as `(n : ℤ)`, turning the goal into the same statement in `ℕ`.

## Usage

```
norm_cast        -- in the goal
norm_cast at h   -- in hypothesis h
```

## Example

With `h : a ≤ b` in `ℕ`, `norm_cast` turns the goal `(a : ℤ) ≤ (b : ℤ)` into `a ≤ b`.

## Notes

- Lean shows a cast as `↑a`. `norm_cast` moves casts outwards, then cancels them across `=`, `≤`
  and `<`.
- Numerals count: `(2 : ℤ)` is the cast of `2 : ℕ`.
