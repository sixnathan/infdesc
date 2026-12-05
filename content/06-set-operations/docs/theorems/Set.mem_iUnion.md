`Set.mem_iUnion : x ∈ ⋃ i, A i ↔ ∃ i, x ∈ A i`, membership in an indexed union.

To prove membership: rewrite, then `use i`. To use it: rewrite at `h`, then `obtain ⟨i, hi⟩ := h`.
