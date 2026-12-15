Applies a "for all" hypothesis to one particular value.

## Example
```example
P : ℕ → Prop
h : ∀ (n : ℕ), P n
⊢ P 7
---
specialize h 7
---
h : P 7
⊢ P 7
```

## Notes
- The general `h` is gone afterwards. To keep it, write `have h7 := h 7`.
- For `h : ∀ x, P x → Q x` you can give both at once: `specialize h a ha`.
