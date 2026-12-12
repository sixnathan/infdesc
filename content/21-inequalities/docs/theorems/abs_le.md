A bound on a magnitude is a pair of bounds; the non-strict version of `abs_lt`.

## Usage
```
abs_le : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b
rw [abs_le] at h
rw [abs_le]          -- on the goal, then constructor
```
