`A ⊆ B`, `A` is a subset of `B`: every element of `A` is an element of `B`.

Type `⊆` as `\sub` or `\subseteq`. By definition, `A ⊆ B` means `∀ x, x ∈ A → x ∈ B`.

- To prove `A ⊆ B`: `intro x hx`, then show `x ∈ B`.
- To use `h : A ⊆ B`: from `hx : x ∈ A`, `h hx : x ∈ B`.

Strict subset `A ⊂ B` (type `\ssub`) means `A ⊆ B` and `¬ B ⊆ A`.
