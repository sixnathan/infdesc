Splitting by a property: `{x ∈ s | p x}.card + {x ∈ s | ¬ p x}.card = s.card`.

Every element of `s` either satisfies `p` or does not, so the two filtered finsets partition `s`.
The finset `s` is an implicit argument; to state the fact as a hypothesis, give it by name:

    have h := Finset.card_filter_add_card_filter_not (s := s) (fun x => x % 2 = 0)
