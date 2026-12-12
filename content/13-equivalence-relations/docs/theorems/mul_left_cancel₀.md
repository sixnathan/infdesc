Cancels a nonzero factor on the left.

## Usage

```
mul_left_cancel₀ : a ≠ 0 → a * b = a * c → b = c
apply mul_left_cancel₀ ha   -- goal b = c becomes a * b = a * c
```
