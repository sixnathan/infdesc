Splits `s` along `t`: the elements outside `t`, plus those inside.

## Usage
```
(s \ t).card + (s ∩ t).card = s.card
have h := Finset.card_sdiff_add_card_inter A B
```

## Notes
- No hypothesis `t ⊆ s` is needed.
