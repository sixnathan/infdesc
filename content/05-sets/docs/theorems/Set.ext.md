`Set.ext : (∀ x, x ∈ A ↔ x ∈ B) → A = B`, the axiom of extensionality for sets.

Two sets with the same elements are equal. The tactic `ext x` applies this theorem and
introduces `x` for you, which is usually more convenient than `apply Set.ext`.
