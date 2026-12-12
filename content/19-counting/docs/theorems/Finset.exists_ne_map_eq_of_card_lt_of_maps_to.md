The pigeonhole principle: if `f` maps `s` into a smaller `t`, two elements of `s` collide.

## Usage
```
Finset.exists_ne_map_eq_of_card_lt_of_maps_to :
  t.card < s.card → Set.MapsTo f ↑s ↑t → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = f y
apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.range 5)
```

## Notes
- `Set.MapsTo f ↑s ↑t` unfolds to `∀ x, x ∈ s → f x ∈ t`; start it with `intro x hx`.
