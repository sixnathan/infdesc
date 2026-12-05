import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: equivalence.de-morgan
title: De Morgan by hand
disabled_tactics: tauto
---

# Intro

Here is the other De Morgan law, which says that "neither `p` nor `q`" means "not `p` and not
`q`". Unlike the boss of the propositional world, this law needs no proof by contradiction.

Both directions use the strategies you already know. Take your time.
-/

variable (p q : Prop)

/-- De Morgan's law: $\neg(p \vee q) \Leftrightarrow \neg p \wedge \neg q$. -/
theorem equivalence_de_morgan : ¬(p ∨ q) ↔ ¬p ∧ ¬q := by
  hint "Prove the two directions one at a time."
  constructor
  · hint "Assume `¬(p ∨ q)`. You then need to prove two negations."
    hint (hidden := true) "Try `intro h`, then `constructor`."
    intro h
    constructor
    · hint (hidden := true) "Assume `p` with `intro hp`; then `apply h` and `left`."
      intro hp
      apply h
      left
      exact hp
    · intro hq
      apply h
      right
      exact hq
  · hint "Assume `¬p ∧ ¬q`, taking it apart. Then assume `p ∨ q`, splitting it into cases. `rintro` can do all of this at once."
    hint (hidden := true) "Try `rintro ⟨hnp, hnq⟩ (hp | hq)`."
    rintro ⟨hnp, hnq⟩ (hp | hq)
    · exact hnp hp
    · exact hnq hq

/-!
# Conclusion

From now on you will not need to prove laws like this by hand every time: they are in Lean's
library, ready for `rw`.
-/
