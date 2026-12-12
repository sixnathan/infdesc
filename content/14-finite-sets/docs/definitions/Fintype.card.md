The number of elements of a finite type `α`.

## Usage

```
Fintype.card (Fin n) = n                                 -- Fintype.card_fin
Fintype.card Bool = 2                                    -- Fintype.card_bool
Fintype.card (α × β) = Fintype.card α * Fintype.card β   -- Fintype.card_prod
```

## Notes

- Lean must know that `α` is finite (`[Fintype α]`). It does for `Fin n`, `Bool`, and products
  and sums of finite types.
