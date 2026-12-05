`f ⁻¹' B`, the preimage of `B` under `f`: the inputs that `f` sends into `B`.

The book writes `f⁻¹[B]`. Type `⁻¹'` as `\-1'`. If `f : X → Y` and `B : Set Y`, then
`f ⁻¹' B : Set X`, and `x ∈ f ⁻¹' B ↔ f x ∈ B` (see `Set.mem_preimage`). This makes sense even when `f`
has no inverse function.
