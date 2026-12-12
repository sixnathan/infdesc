A strict bound on a magnitude is a pair of bounds.

## Usage
```
abs_lt : |a| < b ↔ -b < a ∧ a < b
rw [abs_lt] at h          -- h : -b < a ∧ a < b
rw [abs_lt]               -- on the goal, then constructor
abs_lt.mp h               -- as terms, in each direction
abs_lt.mpr ⟨h1, h2⟩
```
