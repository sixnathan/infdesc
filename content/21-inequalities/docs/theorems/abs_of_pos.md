A positive number is its own magnitude.

## Usage
```
abs_of_pos : 0 < a → |a| = a
rw [abs_of_pos h]    -- h : 0 < a
rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1))]
```

## Notes
- `positivity` can supply the sign proof inline, as in the last line.
