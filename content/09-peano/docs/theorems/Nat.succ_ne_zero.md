Peano's axiom that `0` is not the successor of any natural number.

## Usage
```
Nat.succ_ne_zero n : n + 1 ≠ 0
exact Nat.succ_ne_zero n h    -- h : n + 1 = 0; proves False
```

## Notes
- For `h : 0 = n + 1`, use `h.symm`.
