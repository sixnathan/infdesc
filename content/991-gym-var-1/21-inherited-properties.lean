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
id: gym-var-1.inherited-properties
title: "Inherited properties"
difficulty: 3
tags: equivalence-relations relations
family: The smallest closed set
needs: equivalence-relations
goal_form: intro hsymm hsome hT
---
-/

/-- Let $R$ be a symmetric relation on $X$ such that every $x \in X$ is related to at least one element. Let $T(a,b)$ mean that $S(a,b)$ holds for every transitive relation $S$ on $X$ with $R \subseteq S$. Then $T$ is an equivalence relation. -/
theorem gym_var1_inherited {X : Type} (R T : X → X → Prop) :
    (∀ a b, R a b → R b a) → (∀ a, ∃ b, R a b) → (∀ a b, T a b ↔ ∀ S : X → X → Prop, (∀ x y z, S x y → S y z → S x z) →
      (∀ x y, R x y → S x y) → S a b) → Equivalence T := by
  hint (hidden := true) "Try `intro hsymm hsome hT`."
  intro hsymm hsome hT
  hint (hidden := true) "Of the three properties, which needs a real idea? You have no description of $T$ by chains, only its definition. What does that definition let you do?"
  hint (hidden := true) "To show that $T(a,b)$ implies something about $a$ and $b$, phrase the something as a transitive relation containing $R$."
  hint (hidden := true) "Symmetry: use $S(x,y) :\\Leftrightarrow T(y,x)$. Is it transitive? Does it contain $R$? Do transitivity of $T$ and $R \\subseteq T$ first."
  hint (hidden := true) "Try `have trans : ∀ a b c, T a b → T b c → T a c := by ...`. At the end: `exact ⟨refl, fun {a b} => symm a b, fun {a b c} => trans a b c⟩`."
  have trans : ∀ a b c, T a b → T b c → T a c := by
    intro a b c hab hbc
    apply (hT a c).mpr
    intro S hS hRS
    exact hS a b c ((hT a b).mp hab S hS hRS) ((hT b c).mp hbc S hS hRS)
  have contains : ∀ a b, R a b → T a b := by
    intro a b hab
    apply (hT a b).mpr
    intro S hS hRS
    exact hRS a b hab
  have symm : ∀ a b, T a b → T b a := by
    intro a b hab
    apply (hT a b).mp hab (fun x y => T y x)
    · intro x y z hxy hyz
      exact trans z y x hyz hxy
    · intro x y hxy
      exact contains y x (hsymm x y hxy)
  have refl : ∀ a, T a a := by
    intro a
    obtain ⟨b, hab⟩ := hsome a
    exact trans a b a (contains a b hab) (contains b a (hsymm a b hab))
  exact ⟨refl, fun {a b} => symm a b, fun {a b c} => trans a b c⟩

/-!
# Conclusion
Sets of numbers became relations, and there is no formula for the result any more. Still the same move: to prove something about a smallest object, show that the something is itself a competitor. Here it replaces an induction on chains.

# On paper
*Transitive.* Let $T(a,b)$ and $T(b,c)$, and let $S$ be a transitive relation with $R \subseteq S$. Then $S(a,b)$ and $S(b,c)$, so $S(a,c)$. As $S$ was arbitrary, $T(a,c)$.

*$R \subseteq T$.* If $R(a,b)$, then $S(a,b)$ for every $S$ with $R \subseteq S$, so $T(a,b)$.

*Symmetric.* Define $S(x,y)$ to mean $T(y,x)$. This $S$ is transitive: if $T(y,x)$ and $T(z,y)$, then $T(z,x)$, because $T$ is transitive. And $R \subseteq S$: if $R(x,y)$, then $R(y,x)$, so $T(y,x)$. Now if $T(a,b)$, then by definition of $T$ this particular $S$ has $S(a,b)$, that is, $T(b,a)$.

*Reflexive.* Let $a \in X$ and choose $b$ with $R(a,b)$. Then $R(b,a)$, so $T(a,b)$ and $T(b,a)$, and by transitivity $T(a,a)$.
-/
