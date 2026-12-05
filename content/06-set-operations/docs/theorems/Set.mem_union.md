`Set.mem_union x A B : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B`, membership in a union.

Rewrite with it to turn `∪` into `∨`. As with `∩`, you can also use `left`/`right` and
`rcases h with ha | hb` directly on unions.
