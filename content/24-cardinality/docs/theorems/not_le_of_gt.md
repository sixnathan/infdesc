A strict inequality rules out the reverse non-strict one.

## Usage
```
not_le_of_gt : a < b → ¬ b ≤ a
```

## Notes
- `¬ P` is `P → False`, so `not_le_of_gt h₁ h₂ : False` for `h₁ : a < b` and `h₂ : b ≤ a`.
