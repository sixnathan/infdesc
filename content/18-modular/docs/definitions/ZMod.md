`ZMod n`: the integers modulo `n` (the book's `ℤ/nℤ`), a number system whose elements are the `n` congruence classes.

An integer `a` gives the element `(a : ZMod n)`. Two integers give the same element exactly when they are congruent: `ZMod.intCast_eq_intCast_iff a b n : (a : ZMod n) = (b : ZMod n) ↔ a ≡ b [ZMOD n]`.

Addition and multiplication in `ZMod n` work as usual, so `ring` works there. Example: in `ZMod 7`, `3 * 5 = 1`.
