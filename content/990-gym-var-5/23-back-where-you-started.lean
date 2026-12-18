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
id: gym-var-5.back-where-you-started
title: "Back where you started"
difficulty: 3
tags: functions iteration bijective inverses
family: Undoing a step
---
-/

/-- Let $f : X \to X$ and $n \in \mathbb{N}$ such that doing $f$ exactly $n + 1$ times brings every element back to itself. Then $f$ is bijective. -/
theorem var5_back_where_you_started {X : Type} (f : X → X) (n : ℕ) (h : f^[n + 1] = id) : Function.Bijective f := by
  hint (hidden := true) "What undoes one step of $f$, if $n + 1$ steps do nothing?"
  hint (hidden := true) "$n$ more steps. $f^{n+1}(x)$ is both $f^n(f(x))$ and $f(f^n(x))$. One form is for injective, the other for surjective."
  hint (hidden := true) "`Function.iterate_succ_apply f n x : f^[n + 1] x = f^[n] (f x)`, and with a `'` at the end it is `f (f^[n] x)`."
  hint (hidden := true) "Try `constructor`, `intro a b hab`, `have ha : f^[n] (f a) = a := congrFun h a`."
  constructor
  · intro a b hab
    have ha : f^[n] (f a) = a := congrFun h a
    have hb : f^[n] (f b) = b := congrFun h b
    rw [← ha, hab, hb]
  · intro y
    use f^[n] y
    have k := congrFun h y
    rw [Function.iterate_succ_apply'] at k
    exact k

/-!
# Conclusion
$f^n$ is the inverse of $f$. Turning a square by $90°$ is undone by turning it three more times.

# On paper
*Injective:* let $f(a) = f(b)$. Then $a = f^{n+1}(a) = f^n(f(a)) = f^n(f(b)) = f^{n+1}(b) = b$. *Surjective:* let $y \in X$. Then $y = f^{n+1}(y) = f(f^n(y))$, so $f^n(y)$ is sent to $y$.
-/
