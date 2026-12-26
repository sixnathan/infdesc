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
id: gym-images.everything-you-can-reach
title: "Everything you can reach"
difficulty: 3
tags: images iteration induction
needs: functions peano
---
-/

/-- `iter f n x` is $f^n(x)$: $f$ applied $n$ times to $x$, defined by recursion on $n$. -/
def iter {X : Type} (f : X → X) : ℕ → X → X
  | 0, x => x
  | n + 1, x => f (iter f n x)

lemma iter_zero {X : Type} (f : X → X) (x : X) : iter f 0 x = x := rfl

lemma iter_succ {X : Type} (f : X → X) (n : ℕ) (x : X) : iter f (n + 1) x = f (iter f n x) := rfl

/-- Let $f : X \to X$ and $A \subseteq X$. Write $f^n$ for $f \circ \dots \circ f$ ($n$ times, $f^0 = \mathrm{id}$), and let $U = \bigcup_{n} f^n[A]$. Then $A \subseteq U$, $f[U] \subseteq U$, and $U \subseteq B$ for every $B$ with $A \subseteq B$ and $f[B] \subseteq B$. -/
theorem gym_images_everything_you_can_reach {X : Type} (f : X → X) (A : Set X) :
    A ⊆ ⋃ n : ℕ, iter f n '' A ∧ f '' (⋃ n : ℕ, iter f n '' A) ⊆ ⋃ n : ℕ, iter f n '' A ∧
    ∀ B : Set X, A ⊆ B → f '' B ⊆ B → (⋃ n : ℕ, iter f n '' A) ⊆ B := by
  hint (hidden := true) "`iter f n` is $f^n$. A point of $U$ comes with an $n$ and an $x \\in A$."
  hint (hidden := true) "Second part: if $u = f^n(x)$, which exponent belongs to $f(u)$? Third part: prove by induction on $n$ that $f^n(x) \\in B$ for all $x \\in A$."
  hint (hidden := true) "Try `refine ⟨?_, ?_, ?_⟩`. Use `Set.mem_iUnion.mp` and `Set.mem_iUnion.mpr` to take the union apart and to enter it."
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨0, ⟨x, hx, iter_zero f x⟩⟩
  · rintro y ⟨u, hu, rfl⟩
    obtain ⟨n, x, hx, rfl⟩ := Set.mem_iUnion.mp hu
    exact Set.mem_iUnion.mpr ⟨n + 1, ⟨x, hx, iter_succ f n x⟩⟩
  · intro B hA hB
    have key : ∀ n : ℕ, ∀ x ∈ A, iter f n x ∈ B := by
      intro n
      induction n with
      | zero =>
        intro x hx
        rw [iter_zero]
        exact hA hx
      | succ n ih =>
        intro x hx
        rw [iter_succ]
        exact hB ⟨iter f n x, ih x hx, rfl⟩
    intro y hy
    obtain ⟨n, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
    exact key n x hx

/-!
# Conclusion
$U$ was built from below, step by step, and it is also the smallest set that contains $A$ and is closed under $f$.

# On paper
*$A \subseteq U$:* $x = f^0(x)$. *$f[U] \subseteq U$:* let $u = f^n(x)$ with $x \in A$. Then $f(u) = f^{n+1}(x) \in f^{n+1}[A] \subseteq U$. *Smallest:* let $A \subseteq B$ and $f[B] \subseteq B$. By induction $f^n(x) \in B$ for all $x \in A$: for $n = 0$ this is $x \in B$, and if $f^n(x) \in B$, then $f^{n+1}(x) = f(f^n(x)) \in f[B] \subseteq B$. Every point of $U$ is such an $f^n(x)$.
-/
