`Set.eq_empty_iff_forall_notMem : A = ∅ ↔ ∀ x, x ∉ A`, a set is empty when nothing belongs to it.

To prove `A = ∅`: `rw [Set.eq_empty_iff_forall_notMem]`, then `intro x hx` and derive `False`.
To use `h : A = ∅`: `rw [Set.eq_empty_iff_forall_notMem] at h`, then `h x : x ∉ A`.
