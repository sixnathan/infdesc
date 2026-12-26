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
id: gym-var-1.no-mutual-friends
title: "The club for people without a mutual friend"
difficulty: 2
tags: logic negation
family: Diagonal arguments
needs: quantifiers
---
-/

/-- People in a town may like each other; $x$ may like $x$. Nobody likes exactly those people $x$ who have no mutual friend. Formally: let $R$ be any relation on a set $X$ ($R(x,y)$: $x$ likes $y$). There is no $b \in X$ such that for all $x \in X$, $R(b,x)$ holds if and only if there is no $y$ with both $R(x,y)$ and $R(y,x)$. -/
theorem gym_var1_no_mutual_friends {X : Type} (R : X → X → Prop) :
    ¬ ∃ b, ∀ x, R b x ↔ ¬ ∃ y, R x y ∧ R y x := by
  hint (hidden := true) "Suppose there is such a $b$. Which person would you ask about first?"
  hint (hidden := true) "Does $b$ have a mutual friend? If so, call the friend $y$, and apply the property of $b$ to $y$."
  hint (hidden := true) "So $b$ has no mutual friend. Then the property of $b$ says that $b$ likes $b$. Now look for a mutual friend of $b$."
  hint (hidden := true) "Try `rintro ⟨b, hb⟩`."
  rintro ⟨b, hb⟩
  have hnone : ¬ ∃ y, R b y ∧ R y b := by
    rintro ⟨y, hby, hyb⟩
    have hy := (hb y).mp hby
    apply hy
    use b
  have hbb : R b b := (hb b).mpr hnone
  apply hnone
  use b

/-!
# Conclusion
No list and no sets this time, but the relation $R$ is still a table and $b$ is still a row asked about itself. New: one question is not enough. The contradiction needs first $y$, then $b$.

# On paper
Suppose such a $b$ exists.

First, $b$ has no mutual friend. Suppose $y$ were one: $R(b,y)$ and $R(y,b)$. Since $R(b,y)$, the property of $b$ says that $y$ has no mutual friend. But $b$ is one, because $R(y,b)$ and $R(b,y)$. Contradiction.

Second, since $b$ has no mutual friend, the property of $b$, applied to $x = b$, gives $R(b,b)$. Then $y = b$ satisfies $R(b,y)$ and $R(y,b)$, so $b$ is a mutual friend of itself. This contradicts the first step. Hence no such $b$ exists.
-/
