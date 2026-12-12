`a = b`: `a` and `b` are the same object.

## Usage
```
rfl         -- equal by definition or computation
ring        -- algebraic identities
norm_num    -- numerical facts
linarith    -- from hypotheses (omega on ℕ and ℤ)
rw [h]      -- h : a = b replaces a by b in the goal
rw [← h]    -- replaces b by a
```

## Notes
- `a ≠ b` means `¬ (a = b)`.
