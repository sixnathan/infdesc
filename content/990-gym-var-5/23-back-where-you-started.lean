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
tags: bijective iteration
family: Undoing a step
needs: injections
goal_form: intro h
---
-/

/-- `iter f n x` is $f^n(x)$: $f$ applied $n$ times to $x$, defined by recursion on $n$. -/
def iter {X : Type} (f : X → X) : ℕ → X → X
  | 0, x => x
  | n + 1, x => f (iter f n x)

lemma iter_zero {X : Type} (f : X → X) (x : X) : iter f 0 x = x := rfl

lemma iter_succ {X : Type} (f : X → X) (n : ℕ) (x : X) : iter f (n + 1) x = f (iter f n x) := rfl

/-- The last step can also be taken first. -/
lemma iter_succ' {X : Type} (f : X → X) (n : ℕ) (x : X) : iter f (n + 1) x = iter f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f (iter f (n + 1) x) = f (iter f n (f x))
    rw [ih]

/-- Let $f : X \to X$ and $n \in \mathbb{N}$ such that doing $f$ exactly $n + 1$ times brings every element back to itself: $f^{n+1}(x) = x$ for all $x$. Then $f$ is bijective. -/
theorem var5_back_where_you_started {X : Type} (f : X → X) (n : ℕ) :
    (∀ x, iter f (n + 1) x = x) → Function.Bijective f := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "What undoes one step of $f$, if $n + 1$ steps do nothing?"
  hint (hidden := true) "$n$ more steps. $f^{n+1}(x)$ is both $f^n(f(x))$ (`iter_succ'`) and $f(f^n(x))$ (`iter_succ`). One form is for injective, the other for surjective."
  hint (hidden := true) "Try `constructor`, `intro a b hab`, `have ha := h a`, `rw [iter_succ'] at ha`."
  constructor
  · intro a b hab
    have ha := h a
    have hb := h b
    rw [iter_succ'] at ha hb
    rw [← ha, hab, hb]
  · intro y
    use iter f n y
    have k := h y
    rw [iter_succ] at k
    exact k

/-!
# Conclusion
$f^n$ is the inverse of $f$. Turning a square by $90°$ is undone by turning it three more times.

# On paper
*Injective:* let $f(a) = f(b)$. Then $a = f^{n+1}(a) = f^n(f(a)) = f^n(f(b)) = f^{n+1}(b) = b$. *Surjective:* let $y \in X$. Then $y = f^{n+1}(y) = f(f^n(y))$, so $f^n(y)$ is sent to $y$.
-/
