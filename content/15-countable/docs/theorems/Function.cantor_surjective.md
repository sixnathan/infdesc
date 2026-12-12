Cantor's theorem: no function maps a set onto its power set.

## Usage

```
Function.cantor_surjective (f : α → Set α) : ¬ Function.Surjective f
```

## Notes

- The proof is the diagonal argument, with the set `{x | x ∉ f x}`.
