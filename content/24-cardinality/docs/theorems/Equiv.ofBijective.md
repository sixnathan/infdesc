`Equiv.ofBijective f (hf : Function.Bijective f) : α ≃ β`. Turns a bijective function into an equivalence.

## Example

    exact Cardinal.mk_congr (Equiv.ofBijective f hf)

proves `#α = #β` from a bijection `f : α → β`.
