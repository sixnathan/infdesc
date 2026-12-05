Inclusion–exclusion for two sets: `(s ∪ t).card + (s ∩ t).card = s.card + t.card`.

Stated with addition only, so it is valid in `ℕ` with no side conditions. Both sets are explicit
arguments: `have h := Finset.card_union_add_card_inter A B`, then `omega` or `linarith` can use it.
