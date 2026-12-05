Antisymmetry: `a ≤ b → b ≤ a → a = b`.

To prove `a = b` in a partial order, `apply LE.le.antisymm` and prove both inequalities. With
dot notation, `h1.antisymm h2 : a = b` when `h1 : a ≤ b` and `h2 : b ≤ a`. (Mathlib has the same
fact as `le_antisymm`.)
