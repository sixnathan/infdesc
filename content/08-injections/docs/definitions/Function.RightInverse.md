`Function.RightInverse g f`: `f` undoes `g`, i.e. `f (g y) = y` for all `y` (so `f ∘ g = id`).

By definition it is `Function.LeftInverse f g`, which means `∀ y, f (g y) = y`, so
`hr y : f (g y) = y`. Note the order: the inverse `g` comes first.
