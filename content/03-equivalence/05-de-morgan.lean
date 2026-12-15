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

The other De Morgan law: “neither $p$ nor $q$” means “not $p$ and not $q$”. Unlike the last level of
the propositional world, it needs no proof by contradiction. Both directions use strategies you
already know.
-/

variable (p q : Prop)

/-- De Morgan's law: $\neg(p \vee q) \Leftrightarrow \neg p \wedge \neg q$. -/
theorem equivalence_de_morgan : ¬(p ∨ q) ↔ ¬p ∧ ¬q := by
  hint "Prove the two directions one at a time."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "What may you assume here, and what must you prove?"
    hint (hidden := true) "Assume `¬(p ∨ q)`, then prove two negations."
    hint (hidden := true) "Try `intro h`, then `constructor`."
    intro h
    constructor
    · hint "To prove `¬p`, assume `p`. Which hypothesis gives `False`?"
      hint (hidden := true) "After `intro hp`, `apply h` and prove `p ∨ q`."
      hint (hidden := true) "Try `intro hp`, `apply h`, `left`, `exact hp`."
      intro hp
      apply h
      left
      exact hp
    · hint "This mirrors the previous part."
      hint (hidden := true) "Try `intro hq`, `apply h`, `right`, `exact hq`."
      intro hq
      apply h
      right
      exact hq
  · hint "What may you assume here? Look at the shape of each assumption."
    hint (hidden := true) "`rintro` can split `¬p ∧ ¬q` and case-split `p ∨ q` together."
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

Lean's library has this law as `not_or`, ready for `rw`.

# On paper

($\Rightarrow$) Assume $\neg(p \vee q)$. To prove $\neg p$, suppose $p$. Then $p \vee q$ holds, a contradiction; so $\neg p$. In the same way, supposing $q$ gives $p \vee q$, a contradiction; so $\neg q$. Hence $\neg p \wedge \neg q$.

($\Leftarrow$) Assume $\neg p$ and $\neg q$. To prove $\neg(p \vee q)$, suppose $p \vee q$. If $p$, this contradicts $\neg p$; if $q$, it contradicts $\neg q$. Either way we have a contradiction, so $\neg(p \vee q)$.
-/
