`Function.comp_apply : (g ∘ f) x = g (f x)`, evaluating a composite.

It holds by definition, so `dsimp`, `change` and `rfl` all know it.
