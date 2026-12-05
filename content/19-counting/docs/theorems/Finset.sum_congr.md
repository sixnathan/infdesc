Change a sum term by term: `s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`.

Typical use: `apply Finset.sum_congr rfl`, then `intro x hx` and prove the two summands equal,
knowing `hx : x ∈ s`.
