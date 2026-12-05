`Set.Subset.antisymm : A ⊆ B → B ⊆ A → A = B`, double containment.

The standard way to prove two sets equal: show each is a subset of the other.
`apply Set.Subset.antisymm` leaves the two goals `A ⊆ B` and `B ⊆ A`.
