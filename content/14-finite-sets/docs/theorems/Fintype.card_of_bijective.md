A bijection between finite types shows that they have the same size.

## Usage

```
Fintype.card_of_bijective (hf : Function.Bijective f) :
  Fintype.card α = Fintype.card β   -- f : α → β
```

## Notes

- With `α = Fin n` this is the book's definition of “`β` has `n` elements”.
