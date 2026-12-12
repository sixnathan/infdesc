Pigeonhole: a map from a bigger finite type to a smaller one sends two different inputs to one output.

## Usage

```
Fintype.exists_ne_map_eq_of_card_lt f (h : Fintype.card β < Fintype.card α) :
  ∃ x y, x ≠ y ∧ f x = f y
apply Fintype.exists_ne_map_eq_of_card_lt   -- leaves the size comparison
```
