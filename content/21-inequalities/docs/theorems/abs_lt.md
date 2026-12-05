`abs_lt : |a| < b ↔ -b < a ∧ a < b` — a strict bound on a magnitude is a pair of bounds.

* `rw [abs_lt] at h` turns `h : |a| < b` into `h : -b < a ∧ a < b`.
* `rw [abs_lt]` on the goal, then `constructor`, proves `|a| < b` from two bounds.
* `abs_lt.mp h` and `abs_lt.mpr ⟨h1, h2⟩` go in each direction as terms.
