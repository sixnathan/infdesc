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
id: gym-images.once-is-enough
title: "Once is enough"
difficulty: 2
tags: images composition fixed-points
needs: functions
goal_form: intro he A
---
-/

/-- Let $e : X \to X$ satisfy $e \circ e = e$, and let $A \subseteq X$. Then $e[A] = A$ if and only if $e(a) = a$ for every $a \in A$. -/
theorem gym_images_once_is_enough {X : Type} (e : X → X) :
    e ∘ e = e → ∀ (A : Set X), (e '' A = A ↔ ∀ a ∈ A, e a = a) := by
  hint (hidden := true) "Try `intro he A`."
  intro he A
  hint (hidden := true) "For ($\\Rightarrow$): $a \\in A$ is also a point of $e[A]$. So $a$ is a value of $e$."
  hint (hidden := true) "If $a = e(b)$, then $e(a) = e(e(b))$. Get $e(e(b)) = e(b)$ from `congrFun he b`."
  hint (hidden := true) "Try `constructor`, `intro h a ha`, `rw [← h] at ha`, `obtain ⟨b, hb, rfl⟩ := ha`."
  constructor
  · intro h a ha
    rw [← h] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact congrFun he b
  · intro h
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [h a ha]
      exact ha
    · intro hx
      exact ⟨x, hx, h x hx⟩

/-!
# Conclusion
In general $e[A] = A$ only says that $e$ shuffles $A$. If $e \circ e = e$, there is no shuffling.

# On paper
($\Rightarrow$) Let $a \in A = e[A]$, say $a = e(b)$. Then $e(a) = e(e(b)) = e(b) = a$.

($\Leftarrow$) If $e$ fixes every point of $A$, then $e(a) = a \in A$ for $a \in A$, so $e[A] \subseteq A$; and $a = e(a) \in e[A]$, so $A \subseteq e[A]$.
-/
