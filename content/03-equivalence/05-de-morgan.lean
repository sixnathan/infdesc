import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Field.ZMod

/-!
---
id: equivalence.de-morgan
title: De Morgan by hand
disabled_tactics: tauto
blocked_theorems: not_or_intro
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
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "What can you assume in this direction, and what do you then have to prove?"
    hint (hidden := true) "Assume `¬(p ∨ q)`. You then need to prove two negations."
    hint (hidden := true) "Try `intro h`, then `constructor`."
    intro h
    constructor
    · hint "To prove `¬p`, assume `p` and derive `False`. Which hypothesis can give `False`?"
      hint (hidden := true) "Assume `p` with `intro hp`; then `apply h`, and prove `p ∨ q`."
      hint (hidden := true) "Try `intro hp`, `apply h`, `left`, `exact hp`."
      intro hp
      apply h
      left
      exact hp
    · hint "This is like the previous part."
      hint (hidden := true) "Try `intro hq`, `apply h`, `right`, `exact hq`."
      intro hq
      apply h
      right
      exact hq
  · hint "What can you assume in this direction? Look at the shape of each assumption."
    hint (hidden := true) "Assume `¬p ∧ ¬q`, taking it apart. Then assume `p ∨ q`, splitting it into cases. `rintro` can do all of this at once."
    hint (hidden := true) "Try `rintro ⟨hnp, hnq⟩ (hp | hq)`."
    rintro ⟨hnp, hnq⟩ (hp | hq)
    · hint "Which two hypotheses clash?"
      hint (hidden := true) "Try `exact hnp hp`."
      exact hnp hp
    · hint "Which two hypotheses clash?"
      hint (hidden := true) "Try `exact hnq hq`."
      exact hnq hq

/-!
# Conclusion

From now on you will not need to prove laws like this by hand every time: they are in Lean's
library, ready for `rw`.
-/
