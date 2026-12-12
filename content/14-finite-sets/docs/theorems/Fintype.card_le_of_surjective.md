A surjection never goes from a smaller finite type onto a bigger one.

## Usage

```
Fintype.card_le_of_surjective f (hf : Function.Surjective f) :
  Fintype.card β ≤ Fintype.card α   -- f : α → β
```

## Notes

- The inequality points from the codomain to the domain.
