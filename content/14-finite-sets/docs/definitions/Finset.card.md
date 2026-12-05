`s.card` is the number of elements of the finite set `s`, written `|s|` on paper.

## Example

`({2, 3, 5, 7} : Finset ℕ).card = 4`, and `(Finset.range n).card = n`.

For an explicitly listed set, `rfl` or `decide` can compute the size. For sets involving
variables, use theorems such as `Finset.card_union_le` or `Finset.card_le_card`.
