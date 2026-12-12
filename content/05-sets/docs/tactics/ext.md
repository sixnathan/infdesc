Proves two sets equal by comparing their elements.

## Usage
```
ext x        -- A = B becomes x ∈ A ↔ x ∈ B
ext ⟨a, b⟩   -- for sets of pairs: split the element
```

## Notes
- Name the element. Plain `ext` picks an inaccessible name, shown with `✝`.
- `ext` also proves functions equal, pointwise.
- It fails when Lean knows no extensionality lemma for the goal's type.
