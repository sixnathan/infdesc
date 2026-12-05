`ite_eq_left : c → (if c then a else b) = a`, an `if` whose condition holds picks the first branch.

Usage: with `h : x ∈ A`, `rw [ite_eq_left h]` turns `if x ∈ A then 1 else 0` into `1`.
(Older Mathlib called this `if_pos`.)
