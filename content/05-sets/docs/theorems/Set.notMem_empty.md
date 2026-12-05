`Set.notMem_empty x : x ∉ ∅`, nothing is an element of the empty set.

Since `x ∉ ∅` means `x ∈ ∅ → False`, from `hx : x ∈ ∅` you get `Set.notMem_empty x hx : False`.
