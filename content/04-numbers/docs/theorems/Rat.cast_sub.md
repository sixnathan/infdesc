Casting a rational number to the reals respects subtraction: `↑(r - q) = ↑r - ↑q`.

## Usage
```
theorem Rat.cast_sub (r q : ℚ) : ((r - q : ℚ) : ℝ) = (r : ℝ) - (q : ℝ)
```

## Example
```
example (r q : ℚ) (x : ℝ) (h : x + q = r) : x = ((r - q : ℚ) : ℝ) := by
  rw [Rat.cast_sub]
  linarith
```

## Notes
- It holds for casts into any field of characteristic zero, not only `ℝ`.
