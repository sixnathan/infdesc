Replaces a universal (or implication) hypothesis by a particular instance of it.

## Usage
```
specialize h a       -- h : ∀ x, P x  becomes  h : P a
specialize h a ha    -- h : ∀ x, P x → Q x  becomes  h : Q a
```

## Notes
- The general hypothesis is gone. To keep it, write `have ha' := h a` instead.
