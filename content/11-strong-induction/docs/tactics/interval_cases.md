Splits into one goal for each value a bounded natural number or integer can take.

## Usage
```
interval_cases n             -- with h₁ : 2 ≤ n, h₂ : n < 5: goals for n = 2, 3, 4
interval_cases n <;> omega   -- close every case the same way
```

## Notes
- The bounds come from hypotheses. In `ℕ`, `0 ≤ n` is automatic.
- If a bound is missing, add it with `have`.
- `t1 <;> t2` runs `t2` on every goal `t1` produces.
