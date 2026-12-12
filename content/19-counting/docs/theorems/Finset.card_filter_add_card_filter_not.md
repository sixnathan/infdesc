Splitting by a property: the elements with `p` and those without partition `s`.

## Usage
```
{x ∈ s | p x}.card + {x ∈ s | ¬ p x}.card = s.card
have h := Finset.card_filter_add_card_filter_not (s := s) (fun x => x % 2 = 0)
```

## Notes
- `s` is implicit; name it with `(s := s)` when stating the fact with `have`.
