The pigeonhole principle: if `t.card < s.card` and `f` maps `s` into `t`, then two different
elements of `s` have the same image.

    Finset.exists_ne_map_eq_of_card_lt_of_maps_to :
      t.card < s.card → Set.MapsTo f ↑s ↑t → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = f y

`Set.MapsTo f ↑s ↑t` unfolds to `∀ x, x ∈ s → f x ∈ t`, so it is proved with `intro x hx`.
Usually you `apply` this lemma and name the target set: `apply ... (t := Finset.range 5)`.
