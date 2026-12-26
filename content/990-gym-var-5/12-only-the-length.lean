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
id: gym-var-5.only-the-length
title: "Only the length"
difficulty: 2
tags: words quantifiers counterexamples
family: Only what the map can see
needs: inductive-sets
---
-/

/-- (1) Let $P$ be a property of words such that if $P$ holds for $u$, it holds for every word of the same length. Then $P(uv)$ implies $P(vu)$. (2) A property that holds for the reversal of every word for which it holds need not be of this kind. -/
theorem var5_only_the_length :
    (∀ P : List ℕ → Prop, (∀ u v, u.length = v.length → P u → P v) → ∀ u v, P (u ++ v) → P (v ++ u)) ∧
    ¬ ∀ P : List ℕ → Prop, (∀ u, P u → P u.reverse) → ∀ u v, u.length = v.length → P u → P v := by
  hint (hidden := true) "(2) Which property of a word survives reading it backwards, but is not just about its length?"
  hint (hidden := true) "Being a palindrome: $u = u^R$. Compare $00$ and $01$."
  hint (hidden := true) "Try `constructor`. (1) `List.length_append` gives the lengths. (2) `intro h`, and use `h` for `fun u ↦ u = u.reverse`."
  constructor
  · intro P h u v huv
    apply h (u ++ v) (v ++ u)
    · rw [List.length_append, List.length_append, Nat.add_comm]
    · exact huv
  · intro h
    have k : [0, 1] = [0, 1].reverse := by
      apply h (fun u ↦ u = u.reverse) _ [0, 0] [0, 1] rfl rfl
      intro u hu
      exact congrArg List.reverse hu
    have k' : [0, 1] = [1, 0] := k
    simp at k'

/-!
# Conclusion
In (1), $P$ is a condition on $|u|$: a preimage under the length. Palindromes are not a preimage under the length, because the length cannot tell $00$ from $01$.

# On paper
(1) $uv$ and $vu$ have the same length $|u| + |v|$. (2) Let $P(u)$ mean $u = u^R$. If $u = u^R$, then $u^R = (u^R)^R$, so $P$ holds for $u^R$. But $00$ is a palindrome, and $01$, which has the same length, is not.
-/
