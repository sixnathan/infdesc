`Equivalence R`: `R` is an equivalence relation, i.e. reflexive, symmetric and transitive.

It is a structure with three fields:

    refl  : ∀ x, R x x
    symm  : ∀ {x y}, R x y → R y x
    trans : ∀ {x y z}, R x y → R y z → R x z

To prove it, `constructor` gives the three goals. To use `hR : Equivalence R`, write
`hR.refl x`, `hR.symm h`, `hR.trans h1 h2`.
