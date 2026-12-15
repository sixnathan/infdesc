An `if` whose condition fails equals its second branch.

## Usage
```
rw [ite_eq_right h]   -- h : x ∉ A; if x ∈ A then 1 else 0 becomes 0
```

## Notes
- Older Mathlib called this `if_neg`.
