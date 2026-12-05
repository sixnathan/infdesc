`Set.mem_inter_iff x A B : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B`, membership in an intersection.

Rewrite with it to turn `∩` into `∧`. Because the two sides agree by definition, you can also
take `h : x ∈ A ∩ B` apart directly with `obtain ⟨ha, hb⟩ := h`, and prove `x ∈ A ∩ B` with
`exact ⟨ha, hb⟩`.
