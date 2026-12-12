The number of elements of a finite set `s`, written `|s|` on paper.

## Usage

```
s.card
({2, 3, 5, 7} : Finset ℕ).card = 4   -- rfl or decide
(Finset.range n).card = n            -- Finset.card_range
```

## Notes

- For sets with variables, use theorems such as `Finset.card_union_le` or `Finset.card_le_card`.
