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
id: gym-book-1.left-inverse-surjective
title: "Left inverses are surjective"
difficulty: 1
tags: inverses
needs: injections
goal_form: intro h
---
-/

/-- If $g \circ f = \mathrm{id}_X$ for $f : X \to Y$, $g : Y \to X$, then $g$ is surjective and $f$ is injective: every left inverse is surjective and every right inverse is injective. (Book, Exercises 3.2.28 and 3.E.36) -/
theorem book1_left_inverse_surjective {X Y : Type} (f : X → Y) (g : Y → X) :
    g ∘ f = id → Function.Surjective g ∧ Function.Injective f := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Every $x$ is $g(f(x))$. And $f(a) = f(b)$ gives $a = g(f(a)) = g(f(b)) = b$."
  hint (hidden := true) "`congrFun h x : (g ∘ f) x = id x`; `simp only [Function.comp_apply, id]` tidies it."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro x
    exact ⟨f x, congrFun h x⟩
  · intro a b hab
    have ha := congrFun h a
    have hb := congrFun h b
    simp only [Function.comp_apply, id] at ha hb
    rw [← ha, ← hb, hab]

/-!
# On paper
$g$ is surjective: for $x \in X$, $g(f(x)) = x$, so $x$ is the value of $g$ at $f(x)$.

$f$ is injective: if $f(a) = f(b)$ then $a = g(f(a)) = g(f(b)) = b$.

Read with $g$ as the main function: $f$ is a right inverse of $g$, and it is injective. So the True–False statement 3.E.36 is true.
-/
