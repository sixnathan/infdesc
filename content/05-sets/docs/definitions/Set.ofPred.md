`{x | P x}`, the set of all `x` satisfying the property `P` (set-builder notation).

For a type `α` and a property `P : α → Prop`, `{x | P x} : Set α`. Also written with a type
ascription `{x : α | P x}`, or with a bounded variable `{x ∈ A | P x}`, the elements of `A` with
property `P`.

By definition `a ∈ {x | P x}` means `P a` (see `Set.mem_ofPred_eq`). Internally Lean builds this
set with the function `Set.ofPred` (formerly called `setOf`).

In Lean a *set* `A : Set α` is really a property of elements of `α`: every set has a fixed type of
possible elements.
