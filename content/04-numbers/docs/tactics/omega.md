Decides linear arithmetic over `ℕ` and `ℤ`, including `/` and `%` by constants.

## Usage
```
omega
```

## Example
```
example (x y : ℤ) (h : 2 * x + 1 = 2 * y) : False := by omega
```

## Notes
- Knows `+`, `-` (truncated on `ℕ`), multiplication, `/`, `%` and `∣` by numerals, comparisons, and ∧ ∨ ¬ →.
- Treats `x * y` or `x ^ 2` as unknowns.
- Not for `ℚ` or `ℝ`. Use `linarith` there.
