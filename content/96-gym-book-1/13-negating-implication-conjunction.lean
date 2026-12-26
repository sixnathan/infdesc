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
id: gym-book-1.negating-implication-conjunction
title: "Negating implications and conjunctions"
difficulty: 1
tags: logic equivalence
disabled_tactics: simp norm_num tauto
needs: equivalence
---
-/

/-- $\neg(p \Rightarrow q) \equiv p \wedge \neg q$, and $\neg(p \wedge q) \equiv p \Rightarrow \neg q$. (Book, Exercises 1.3.27 and 1.3.28) -/
theorem book1_negating_implication_conjunction (p q : Prop) : (¬(p → q) ↔ p ∧ ¬q) ∧ (¬(p ∧ q) ↔ (p → ¬q)) := by
  hint (hidden := true) "Only $\\neg(p \\Rightarrow q) \\to p$ needs classical reasoning: if $\\neg p$, then $p \\Rightarrow q$ holds vacuously."
  hint (hidden := true) "In that direction, use `by_cases hp : p`."
  hint (hidden := true) "Try `constructor`, then `constructor` again."
  constructor
  · constructor
    · intro h
      by_cases hp : p
      · exact ⟨hp, fun hq ↦ h (fun _ ↦ hq)⟩
      · exfalso
        exact h (fun hp' ↦ absurd hp' hp)
    · rintro ⟨hp, hnq⟩ h
      exact hnq (h hp)
  · constructor
    · intro h hp hq
      exact h ⟨hp, hq⟩
    · rintro h ⟨hp, hq⟩
      exact h hp hq

/-!
# On paper
(1) Suppose $\neg(p \Rightarrow q)$. If $p$ were false, $p \Rightarrow q$ would hold vacuously; so $p$ is true. If $q$ were true, $p \Rightarrow q$ would hold; so $\neg q$. Conversely, from $p$ and $\neg q$, assuming $p \Rightarrow q$ gives $q$, a contradiction.

(2) If $\neg(p \wedge q)$ and $p$, then $q$ would give $p \wedge q$; so $\neg q$. Conversely, if $p \Rightarrow \neg q$ and $p \wedge q$, then $\neg q$ and $q$, a contradiction.

So to refute a conjunction, one may assume the first conjunct and refute the second.
-/
