`Function.Surjective f`: `f` is surjective (onto). Every element of the codomain is an output.

## Usage
```
intro y                    -- to prove it, then use x
obtain ⟨x, hx⟩ := hf y     -- use it at one y
choose g hg using hf       -- use it at every y at once
```

## Notes
- By definition it means `∀ y, ∃ x, f x = y`.
