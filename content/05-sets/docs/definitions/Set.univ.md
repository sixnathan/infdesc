`Set.univ`, the universal set: the set of all elements of a type.

For `α : Type`, `(Set.univ : Set α)` contains every `x : α` (see `Set.mem_univ`). Every
`A : Set α` is a subset of it. The complement of `A` (next world) is taken relative to this set.
