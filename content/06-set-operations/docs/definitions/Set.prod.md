`A ×ˢ B`, the Cartesian product: all pairs `(a, b)` with `a ∈ A` and `b ∈ B`.

Type `×ˢ` as `\times\^s`. If `A : Set α` and `B : Set β` then `A ×ˢ B : Set (α × β)`. A pair
`p : α × β` has components `p.1` and `p.2`, and `p ∈ A ×ˢ B ↔ p.1 ∈ A ∧ p.2 ∈ B`
(see `Set.mem_prod`). The plain `×` is for *types*: `α × β` is the type of all pairs.
