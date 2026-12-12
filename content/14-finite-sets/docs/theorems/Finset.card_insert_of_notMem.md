Adding a new element to a finite set raises its size by one.

## Usage

```
Finset.card_insert_of_notMem (h : a ∉ s) : (insert a s).card = s.card + 1
```

## Notes

- If `a ∈ s` already, the size doesn't change.
