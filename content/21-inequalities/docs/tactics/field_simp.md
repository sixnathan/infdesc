Clears denominators, using facts that they are non-zero.

## Usage
```
field_simp       -- then usually ring
field_simp at h  -- in hypothesis h
```

## Example
```
example (x : ℝ) (hx : x ≠ 0) : (x - 1) ^ 2 / x = x - 2 + 1 / x := by
  field_simp
  ring
```

## Notes
- It finds `b ≠ 0` from hypotheses like `hb : b ≠ 0` or `hb : 0 < b`, or by simple arguments.
- A denominator left over means it could not prove that one non-zero. Prove it with `have` first.
