`Function.Bijective f`: `f` is a bijection, both injective and surjective.

## Usage
```
constructor               -- prove injective, then surjective
obtain ⟨hi, hs⟩ := h      -- use h : Function.Bijective f
```

## Notes
- By definition it means `Function.Injective f ∧ Function.Surjective f`.
