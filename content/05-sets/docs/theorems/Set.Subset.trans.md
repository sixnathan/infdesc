Subset is transitive.

## Usage
```
Set.Subset.trans : A ⊆ B → B ⊆ C → A ⊆ C
Set.Subset.trans hAB hBC : A ⊆ C
```

## Notes
- Element by element, `hBC (hAB hx)` proves `x ∈ C` from `hx : x ∈ A`.
