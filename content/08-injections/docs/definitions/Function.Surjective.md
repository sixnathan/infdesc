`Function.Surjective f`: `f` is surjective (onto), i.e. every element of the codomain is an output.

By definition `Function.Surjective f` means `∀ y, ∃ x, f x = y`.

- To prove it: `intro y`, then `use x` for a suitable `x`.
- To use `hf`: `obtain ⟨x, hx⟩ := hf y`, or `choose g hg using hf` for all `y` at once.
