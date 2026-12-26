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
id: gym-var-5.shadows
title: "Shadows"
difficulty: 2
tags: sets counterexamples
family: There is, inside there is
needs: set-operations
---
-/

/-- The shadow of a set of points on the first axis. -/
def shadow {X Y : Type} (S : Set (X × Y)) : Set X := {x | ∃ y, (x, y) ∈ S}

/-- The shadow of a set $S$ of points $(x, y)$ is the set of all $x$ such that $(x, y) \in S$ for some $y$. (1) If you keep only the points of $S$ whose first coordinate lies in $A$, the shadow becomes its intersection with $A$. (2) The shadow of $S \cap T$ is not always the intersection of the two shadows. -/
theorem var5_shadows {X Y : Type} :
    (∀ (S : Set (X × Y)) (A : Set X), shadow (S ∩ {p | p.1 ∈ A}) = shadow S ∩ A) ∧
    ¬ ∀ S T : Set (ℕ × ℕ), shadow S ∩ shadow T ⊆ shadow (S ∩ T) := by
  hint (hidden := true) "(1) How many points do you have to find on each side? (2) How many do you get from $x \\in \\mathrm{shadow}(S) \\cap \\mathrm{shadow}(T)$?"
  hint (hidden := true) "(2) Put one point of $S$ above a point of $T$: the same $x$, a different $y$."
  hint (hidden := true) "Try `constructor`. For (2), `intro h`, then `have h1 : 0 ∈ shadow {(0, 0)} ∩ shadow {(0, 1)} := ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩`."
  constructor
  · intro S A
    ext x
    constructor
    · rintro ⟨y, hS, hA⟩
      exact ⟨⟨y, hS⟩, hA⟩
    · rintro ⟨⟨y, hS⟩, hA⟩
      exact ⟨y, hS, hA⟩
  · intro h
    have h1 : 0 ∈ shadow ({(0, 0)} : Set (ℕ × ℕ)) ∩ shadow ({(0, 1)} : Set (ℕ × ℕ)) :=
      ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
    obtain ⟨y, hy0, hy1⟩ := h _ _ h1
    have e0 : ((0 : ℕ), y) = (0, 0) := hy0
    have e1 : ((0 : ℕ), y) = (0, 1) := hy1
    have a : y = 0 := congrArg Prod.snd e0
    have b : y = 1 := congrArg Prod.snd e1
    omega

/-!
# Conclusion
A shadow is an image, under $(x, y) \mapsto x$. (1) works because the condition on $x$ needs no second point.

# On paper
(1) $x$ is in the left side if there is $y$ with $(x, y) \in S$ and $x \in A$. The condition $x \in A$ does not mention $y$, so this says: there is $y$ with $(x, y) \in S$, and $x \in A$. (2) Let $S = \{(0,0)\}$ and $T = \{(0,1)\}$. Both shadows are $\{0\}$, but $S \cap T = \emptyset$ has an empty shadow.
-/
