`[PartialOrder α]`: the type `α` carries a partial order `≤`, which is reflexive (`le_rfl`),
antisymmetric (`le_antisymm`) and transitive (`le_trans`).

Examples: `≤` on `ℕ`, `ℤ` or `ℝ` (these are even total), and `⊆` on `Set α` (not total: two sets
may be incomparable). `a < b` means `a ≤ b ∧ ¬ b ≤ a`.
