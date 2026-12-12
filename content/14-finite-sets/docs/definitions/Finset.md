The finite sets of elements of `α`.

## Usage

```
({1, 2, 3} : Finset ℕ)   -- list the elements
Finset.range n           -- {0, 1, …, n - 1}
s ∪ t   s ∩ t   s \ t   s ⊆ t   s.card
```

## Notes

- Order and repetition don't matter: `{1, 2} = {2, 1, 1}`.
