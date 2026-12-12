Set-builder notation: `{x | P x}` is the set of all `x` with property `P`.

## Usage
```
{x | P x}        -- : Set α, for P : α → Prop
{x : α | P x}    -- with the type written out
{x ∈ A | P x}    -- the elements of A with property P
```

## Notes
- `a ∈ {x | P x}` means `P a` by definition. See `Set.mem_ofPred_eq`.
- In Lean a set `A : Set α` is a property of elements of `α`. Lean builds it with `Set.ofPred`.
