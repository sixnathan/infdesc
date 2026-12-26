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
id: gym-drills.equivalence-2-2
title: An equivalence in 3 propositions (2)
disabled_tactics: tauto
difficulty: 2
tags: logic equivalence
needs: equivalence
---
-/

/-- For all propositions $p, q, r$: $((\neg r \land p) \lor q) \leftrightarrow (\neg (p \to r) \lor q)$. -/
theorem drill_equivalence_2_2 (p q r : Prop) : ((¬r ∧ p) ∨ q) ↔ (¬(p → r) ∨ q) := by
  hint (hidden := true) "Prove each direction, by cases on the `∨`. The `q` cases are the same on both sides."
  constructor
  · rintro (⟨hnr, hp⟩ | hq)
    · hint (hidden := true) "If `p → r` held, `p` would give `r`."
      left
      intro h
      exact hnr (h hp)
    · right
      exact hq
  · rintro (h | hq)
    · hint (hidden := true) "Show `¬r` and `p` separately; each by contradiction with `h`."
      left
      constructor
      · intro hr
        exact h (fun _ ↦ hr)
      · by_contra hnp
        exact h (fun hp ↦ absurd hp hnp)
    · right
      exact hq

/-!
# On paper
Both sides are "$\ldots \lor q$", so it is enough to show $\neg r \land p$ iff $\neg (p \to r)$. If $\neg r$ and $p$, then $p \to r$ would give $r$, so $\neg (p \to r)$. Conversely, if $\neg (p \to r)$: were $r$ true, $p \to r$ would hold, so $\neg r$; were $p$ false, $p \to r$ would hold (its premise never holds), so $p$.
-/
