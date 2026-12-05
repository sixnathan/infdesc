`Fintype.card α` is the number of elements of a finite type `α`.

It makes sense when Lean knows that `α` is finite (an instance `[Fintype α]`), which it does for
`Fin n`, `Bool`, and products and sums of finite types.

## Examples

- `Fintype.card (Fin n) = n` (`Fintype.card_fin`)
- `Fintype.card Bool = 2` (`Fintype.card_bool`)
- `Fintype.card (α × β) = Fintype.card α * Fintype.card β` (`Fintype.card_prod`)
