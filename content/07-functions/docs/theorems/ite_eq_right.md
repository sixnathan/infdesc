`ite_eq_right : ¬c → (if c then a else b) = b`, an `if` whose condition fails picks the second branch.

## Usage
```
rw [ite_eq_right h]   -- h : x ∉ A; if x ∈ A then 1 else 0 becomes 0
```

## Notes
- Older Mathlib called this `if_neg`.
