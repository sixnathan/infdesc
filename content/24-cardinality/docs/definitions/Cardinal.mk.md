`#α` (`Cardinal.mk α`) is the cardinality of the type `α`, a cardinal number.

Available as `#α` after `open Cardinal`. For a set `s : Set α`, `#s` is the cardinality of `s`.

- `#α = #β` exactly when there is a bijection `α → β` (`Cardinal.mk_congr`, `Cardinal.eq`).
- `#α ≤ #β` exactly when there is an injection `α → β` (`Cardinal.mk_le_of_injective`).
- `#α < #β` means `#α ≤ #β` and `#α ≠ #β`.

Cardinals can be added, multiplied and exponentiated: see the Cardinal Arithmetic world.
