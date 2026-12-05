`ite_eq_right : ¬c → (if c then a else b) = b`, an `if` whose condition fails picks the second branch.

Usage: with `h : x ∉ A`, `rw [ite_eq_right h]` turns `if x ∈ A then 1 else 0` into `0`.
(Older Mathlib called this `if_neg`.)
