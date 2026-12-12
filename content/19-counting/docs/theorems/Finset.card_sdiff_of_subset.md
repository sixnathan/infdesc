Counting a complement inside a superset.

## Usage
```
Finset.card_sdiff_of_subset : s ⊆ t → (t \ s).card = t.card - s.card
rw [Finset.card_sdiff_of_subset h]
```

## Notes
- The hypothesis matters: subtraction in `ℕ` is truncated.
