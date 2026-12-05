Counting a complement: if `h : s ⊆ t` then `(t \ s).card = t.card - s.card`.

The hypothesis matters because subtraction in `ℕ` is truncated.
Usage: `rw [Finset.card_sdiff_of_subset h]`.
