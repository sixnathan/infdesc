`Fintype.exists_ne_map_eq_of_card_lt f (h : Fintype.card β < Fintype.card α) : ∃ x y, x ≠ y ∧ f x = f y`.

The pigeonhole principle: a function from a bigger finite set to a smaller one sends two different
inputs to the same output.

## Example

`apply Fintype.exists_ne_map_eq_of_card_lt` turns a goal `∃ x y, x ≠ y ∧ f x = f y` into the
size comparison.
