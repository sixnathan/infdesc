`#α` (`Cardinal.mk α`) is the cardinality of the type `α`, a cardinal number.

## Usage
```
#α      -- after open Cardinal
#s      -- for a set s : Set α
```

## Notes
- `#α = #β` exactly when there is a bijection `α → β` (`Cardinal.mk_congr`).
- `#α ≤ #β` exactly when there is an injection `α → β` (`Cardinal.mk_le_of_injective`).
- `#α < #β` means `#α ≤ #β` and `#α ≠ #β`.
