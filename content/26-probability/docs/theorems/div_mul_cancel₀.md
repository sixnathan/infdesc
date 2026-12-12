Dividing by `b` and then multiplying by `b` cancels.

## Usage
```
div_mul_cancel₀ : b ≠ 0 → a / b * b = a
rw [div_mul_cancel₀ _ h]   -- h : b ≠ 0
```
