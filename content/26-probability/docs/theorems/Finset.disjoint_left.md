`Disjoint s t ↔ ∀ a, a ∈ s → a ∉ t`.

Use `rw [Finset.disjoint_left]` to prove disjointness one element at a time: then
`intro x hxs hxt` and derive `False`.
