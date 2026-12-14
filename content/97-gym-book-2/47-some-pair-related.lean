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
id: gym-book-2.some-pair-related
title: Relating sets when some pair is related
difficulty: 2
tags: relations equivalence-relations
---

# Intro

The answer is "sometimes"; we prove exactly when: precisely when $\sim$ relates every pair. Nonempty subsets are `{A : Set X // A.Nonempty}`, with `A.1` the set.
-/

/-- Let $\sim$ be an equivalence relation on $X$ and define $A \approx B \iff \exists x \in A, \exists y \in B, x \sim y$ on $\mathcal{P}(X) \setminus \{\varnothing\}$. Then $\approx$ is an equivalence relation if and only if $x \sim y$ for all $x, y \in X$. (Book, Exercise 5.E.23) -/
theorem gym_book2_some_pair_related {X : Type*} (E : X → X → Prop) (hE : Equivalence E) :
    Equivalence (fun A B : {A : Set X // A.Nonempty} => ∃ x ∈ A.1, ∃ y ∈ B.1, E x y) ↔
      ∀ x y, E x y := by
  hint (hidden := true) "Transitivity can fail through a set $B$ that meets two classes: $\\{x\\} \\approx \\{x, y\\} \\approx \\{y\\}$."
  hint (hidden := true) "Use `h.trans` on `⟨{x}, ⟨x, rfl⟩⟩`, `⟨{x, y}, ⟨x, by simp⟩⟩` and `⟨{y}, ⟨y, rfl⟩⟩`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h x y
    have h1 : ∃ u ∈ ({x} : Set X), ∃ v ∈ ({x, y} : Set X), E u v := ⟨x, rfl, x, by simp, hE.refl x⟩
    have h2 : ∃ u ∈ ({x, y} : Set X), ∃ v ∈ ({y} : Set X), E u v := ⟨y, by simp, y, rfl, hE.refl y⟩
    obtain ⟨u, hu, v, hv, huv⟩ :=
      h.trans (x := ⟨{x}, ⟨x, rfl⟩⟩) (y := ⟨{x, y}, ⟨x, by simp⟩⟩) (z := ⟨{y}, ⟨y, rfl⟩⟩) h1 h2
    have hu' : u = x := hu
    have hv' : v = y := hv
    rw [← hu', ← hv']
    exact huv
  · intro hall
    refine ⟨fun A => ?_, fun {A B} _ => ?_, fun {A B C} _ _ => ?_⟩
    · obtain ⟨a, ha⟩ := A.2
      exact ⟨a, ha, a, ha, hall a a⟩
    · obtain ⟨a, ha⟩ := A.2
      obtain ⟨b, hb⟩ := B.2
      exact ⟨b, hb, a, ha, hall b a⟩
    · obtain ⟨a, ha⟩ := A.2
      obtain ⟨c, hc⟩ := C.2
      exact ⟨a, ha, c, hc, hall a c⟩

/-!
# On paper
If $\sim$ relates every pair, then $A \approx B$ for all inhabited $A, B$ (pick any $a \in A$, $b \in B$), so $\approx$ is an equivalence relation. Conversely suppose $\approx$ is one and let $x, y \in X$. Then $\{x\} \approx \{x, y\}$ (as $x \sim x$) and $\{x, y\} \approx \{y\}$ (as $y \sim y$), so $\{x\} \approx \{y\}$ by transitivity, which says $x \sim y$. So $\approx$ is an equivalence relation sometimes, but not always.
-/
