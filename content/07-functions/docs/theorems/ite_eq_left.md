`ite_eq_left : c → (if c then a else b) = a`, an `if` whose condition holds picks the first branch.

## Usage
```
rw [ite_eq_left h]    -- h : x ∈ A; if x ∈ A then 1 else 0 becomes 1
```

## Notes
- Older Mathlib called this `if_pos`.
