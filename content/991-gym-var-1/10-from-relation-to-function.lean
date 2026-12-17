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
id: gym-var-1.from-relation-to-function
title: "When a function exists"
difficulty: 3
tags: relations functions choice general
family: Factoring through a map
---
-/

/-- Let $X, Y, Z$ be sets with $Z$ nonempty, and let $R \subseteq X \times Y$ and $S \subseteq X \times Z$ be any relations. There is a function $h : Y \to Z$ such that $h(y) = z$ whenever some $x$ has $R(x,y)$ and $S(x,z)$, if and only if: whenever $R(x,y)$, $S(x,z)$, $R(x',y)$ and $S(x',z')$, then $z = z'$. -/
theorem gym_var1_relation_to_function {X Y Z : Type} [Nonempty Z]
    (R : X → Y → Prop) (S : X → Z → Prop) :
    (∃ h : Y → Z, ∀ x y z, R x y → S x z → h y = z) ↔
      ∀ x x' y z z', R x y → S x z → R x' y → S x' z' → z = z' := by
  hint (hidden := true) "Fix one $y$. Which elements $z$ are forced to be $h(y)$? How many of them can there be?"
  hint (hidden := true) "Either some $x$ and $z$ have $R(x,y)$ and $S(x,z)$, and then the condition says that $z$ is the only forced value. Or nothing is forced."
  hint (hidden := true) "For each $y$ show that a suitable value exists: `have hval : ∀ y, ∃ v, ∀ x z, R x y → S x z → v = z`. Split on whether some $x$ and $z$ have $R(x,y)$ and $S(x,z)$."
  hint (hidden := true) "Try `constructor`."
  constructor
  · rintro ⟨h, hh⟩ x x' y z z' hR hS hR' hS'
    rw [← hh x y z hR hS, ← hh x' y z' hR' hS']
  · intro H
    have hval : ∀ y, ∃ v, ∀ x z, R x y → S x z → v = z := by
      intro y
      by_cases hy : ∃ x z, R x y ∧ S x z
      · obtain ⟨x₀, z₀, hR₀, hS₀⟩ := hy
        use z₀
        intro x z hR hS
        exact H x₀ x y z₀ z hR₀ hS₀ hR hS
      · obtain ⟨z₀⟩ := ‹Nonempty Z›
        use z₀
        intro x z hR hS
        exfalso
        apply hy
        use x, z
    choose h hh using hval
    use h
    intro x y z hR hS
    exact hh y x z hR hS

/-!
# Conclusion
The general form, without functions on the right-hand side. With $R$ the graph of $f$ and $S$ the graph of $g$ it says: $g = h \circ f$ for some $h$ if and only if $f(x) = f(x')$ implies $g(x) = g(x')$. The squares and the differences are special cases.

# On paper
($\Rightarrow$) Let $h$ be such a function, and suppose $R(x,y)$, $S(x,z)$, $R(x',y)$, $S(x',z')$. Then $h(y) = z$ and $h(y) = z'$, so $z = z'$.

($\Leftarrow$) Suppose the condition holds. Fix $y \in Y$, and call $z$ *forced* if some $x$ has $R(x,y)$ and $S(x,z)$. If $z$ and $z'$ are both forced, by $x$ and $x'$, the condition gives $z = z'$. So at most one element is forced. If one is, let $h(y)$ be that element. If none is, let $h(y)$ be any element of $Z$, which is possible because $Z \neq \emptyset$.

This defines $h : Y \to Z$. If $R(x,y)$ and $S(x,z)$, then $z$ is forced for $y$, so $h(y) = z$.
-/
