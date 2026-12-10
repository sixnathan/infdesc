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
id: equivalence.rw-lemma
title: Library equivalences
new_theorems: not_or not_not
disabled_tactics: tauto
---

# Intro

Lean's library contains many logical equivalences, and you can `rw` with any of them. Two of
them are now in your inventory:

- `not_or : ¬(p ∨ q) ↔ ¬p ∧ ¬q` (the law you just proved);
- `not_not : ¬¬p ↔ p` (double negation).

The propositions `p`, `q` are filled in automatically when Lean finds the pattern in the goal or
hypothesis.
-/

variable (p q : Prop)

/-- If $\neg(p \vee \neg q)$, then $q \wedge \neg p$. -/
theorem equivalence_rw_lemma (h : ¬(p ∨ ¬q)) : q ∧ ¬p := by
  hint "`h` is the negation of an `∨`. Is there a theorem in your inventory for that shape?"
  hint (hidden := true) "Rewrite `h` with `not_or`, and then with `not_not`."
  hint (hidden := true) "Try `rw [not_or, not_not] at h`."
  rw [not_or, not_not] at h
  hint "What shape is `h` now?"
  hint (hidden := true) "Take `h` apart and split the goal."
  hint (hidden := true) "Try `obtain ⟨hnp, hq⟩ := h`, then `constructor`."
  obtain ⟨hnp, hq⟩ := h
  constructor
  · exact hq
  · exact hnp

/-!
# Conclusion

The order matters: `not_not` only applies after `not_or` has exposed the `¬¬q`.
-/
