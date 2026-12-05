Proves `a = b` when both sides are equal by definition (for example, they compute to the same value).

## Usage

```
rfl
```

## Examples

```
example : (2 : ℕ) + 3 = 5 := by rfl
example (x : ℝ) : x = x := by rfl
```

## Notes

`rfl` also proves `p ↔ p` and `a ≤ a` for many orders. It cannot prove equations that need
an argument, such as `x + y = y + x`; use `ring` for those.
