`Set.mem_ofPred_eq : (a ∈ {x | p x}) = p a`, membership in a set-builder set.

An object belongs to `{x | p x}` exactly when it satisfies `p`. Since this is an equation, use it
with `rw [Set.mem_ofPred_eq]` or `simp only [Set.mem_ofPred_eq]` (both also work `at h`).

The two sides are equal *by definition*, so `exact`, `intro` and `obtain` usually see through the
membership without rewriting. Rewriting makes the goal easier to read.
