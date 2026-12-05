`Function.Bijective f`: `f` is a bijection, both injective and surjective.

By definition `Function.Bijective f` means `Function.Injective f ∧ Function.Surjective f`, so use
`constructor` to prove it and `obtain ⟨hi, hs⟩ := h` to use it.
