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
id: gym-book-1.iff-via-inverse
title: "Proving an iff through its inverse"
difficulty: 1
tags: logic equivalence
disabled_tactics: tauto
needs: equivalence
---
-/

/-- $p \Leftrightarrow q \equiv (p \Rightarrow q) \wedge (\neg p \Rightarrow \neg q)$. (Book, Exercise 1.E.11) -/
theorem book1_iff_via_inverse (p q : Prop) : (p ↔ q) ↔ (p → q) ∧ (¬p → ¬q) := by
  hint (hidden := true) "$\\neg p \\Rightarrow \\neg q$ is the contrapositive of $q \\Rightarrow p$. Going back needs a proof by contradiction."
  hint (hidden := true) "To get $q \\to p$ from $\\neg p \\to \\neg q$: assume $q$, then `by_contra hnp`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h
    exact ⟨h.mp, fun hnp hq ↦ hnp (h.mpr hq)⟩
  · rintro ⟨h1, h2⟩
    constructor
    · exact h1
    · intro hq
      by_contra hnp
      exact h2 hnp hq

/-!
# On paper
($\Rightarrow$) If $p \Leftrightarrow q$, then $p \Rightarrow q$. And if $\neg p$, then $q$ would give $p$, a contradiction; so $\neg q$.

($\Leftarrow$) Assume $p \Rightarrow q$ and $\neg p \Rightarrow \neg q$. We need $q \Rightarrow p$: assume $q$ and suppose $\neg p$. Then $\neg q$, contradicting $q$. So $p$.

This suggests proving '$p$ iff $q$' by proving $p \Rightarrow q$ and then, instead of $q \Rightarrow p$, that $\neg p$ implies $\neg q$.
-/
