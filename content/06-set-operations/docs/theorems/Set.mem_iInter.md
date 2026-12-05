`Set.mem_iInter : x ∈ ⋂ i, A i ↔ ∀ i, x ∈ A i`, membership in an indexed intersection.

To prove membership: rewrite, then `intro i`. To use it: rewrite at `h`, then `h i : x ∈ A i`.
