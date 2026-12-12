Clears a non-zero denominator from the right side of an equation.

## Usage
```
eq_div_iff (hc : c ≠ 0) : a = b / c ↔ a * c = b
rw [eq_div_iff hx']    -- hx' : x - 1 ≠ 0
```
