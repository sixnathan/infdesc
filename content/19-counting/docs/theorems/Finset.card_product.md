The product principle: `(s ×ˢ t).card = s.card * t.card`.

`s ×ˢ t` is the finset of all pairs `(a, b)` with `a ∈ s` and `b ∈ t`. Choosing a pair means
choosing a first coordinate and then a second one, so the counts multiply.

Example: `rw [Finset.card_product]` turns `(A ×ˢ B).card` into `A.card * B.card`.
