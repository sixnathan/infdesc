Checks every value of a number that lies between two bounds.

Use it when only finitely many whole numbers are possible.

## Example
```example
n : ℕ
h₁ : 2 ≤ n
h₂ : n < 5
⊢ n ∣ 12
---
interval_cases n
---
⊢ 2 ∣ 12

⊢ 3 ∣ 12

⊢ 4 ∣ 12
```

## Other forms
```
-- close every case in the same way
interval_cases n <;> norm_num
```

## Notes
- The bounds must be among your hypotheses. If one is missing, prove it with `have`.
- In `ℕ` you don't need `0 ≤ n`.
