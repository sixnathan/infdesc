Inclusion–exclusion for two sets, stated with addition only, so it holds in `ℕ` unconditionally.

## Usage
```
(s ∪ t).card + (s ∩ t).card = s.card + t.card
have h := Finset.card_union_add_card_inter A B    -- then omega or linarith
```
