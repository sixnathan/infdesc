`A.Nonempty` says the set `A` is *inhabited*: it has an element.

## Usage
```
use a              -- prove A.Nonempty, then show a ∈ A
obtain ⟨x, hx⟩ := h  -- use h : A.Nonempty
```

## Notes
- By definition `A.Nonempty` means `∃ x, x ∈ A`.
- It is equivalent to `A ≠ ∅` by classical logic, but the two statements differ.
