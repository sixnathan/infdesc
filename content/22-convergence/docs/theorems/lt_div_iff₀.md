Multiplies out a positive denominator on the right of `<`.

## Usage
```
lt_div_iff₀ (hc : 0 < c) : a < b / c ↔ a * c < b
```

## Example
```
rw [lt_div_iff₀ hc] at h    -- x < ε / (|c| + 1)  becomes  x * (|c| + 1) < ε
```
