`Set.Subset.trans : A ⊆ B → B ⊆ C → A ⊆ C`, subset is transitive.

Usage: if `hAB : A ⊆ B` and `hBC : B ⊆ C`, then `Set.Subset.trans hAB hBC : A ⊆ C`.
Equivalently, for `hx : x ∈ A`, the term `hBC (hAB hx)` proves `x ∈ C`.
