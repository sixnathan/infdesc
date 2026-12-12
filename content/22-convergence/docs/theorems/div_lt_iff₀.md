Multiplies out a positive denominator on the left of `<`.

## Usage
```
div_lt_iff₀ (hc : 0 < c) : a / c < b ↔ a < b * c
```

## Example
```
rw [div_lt_iff₀ hε] at hN          -- 1 / ε < N  becomes  1 < N * ε
rw [div_lt_iff₀ (by positivity)]   -- in the goal
```
