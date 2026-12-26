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
id: gym-book-1.surjection-then-injection
title: "Every function factors through its image"
difficulty: 2
tags: surjective injective
needs: cardinality
---

# Intro

For `S : Set Y`, the type `S` has elements `⟨y, h⟩` with `h : y ∈ S`; `Subtype.val` forgets `h` and is injective (`Subtype.val_injective`).
-/

/-- Let $f : X \to Y$. There are a set $Z$ and functions $p : X \to Z$, $i : Z \to Y$ with $p$ surjective, $i$ injective and $f = i \circ p$. (Book, Exercise 3.2.15) -/
theorem book1_surjection_then_injection {X Y : Type} (f : X → Y) :
    ∃ (Z : Type) (p : X → Z) (i : Z → Y), Function.Surjective p ∧ Function.Injective i ∧ f = i ∘ p := by
  hint (hidden := true) "Take $Z = f[X]$, the range of $f$; $p$ is $f$ with smaller codomain and $i$ is the inclusion."
  hint (hidden := true) "Try `refine ⟨Set.range f, fun x ↦ ⟨f x, x, rfl⟩, Subtype.val, ?_, Subtype.val_injective, rfl⟩`."
  refine ⟨Set.range f, fun x ↦ ⟨f x, x, rfl⟩, Subtype.val, ?_, Subtype.val_injective, rfl⟩
  rintro ⟨y, x, rfl⟩
  exact ⟨x, rfl⟩

/-!
# On paper
Let $Z = f[X] \subseteq Y$, define $p : X \to Z$ by $p(x) = f(x)$ (which lies in $Z$), and let $i : Z \to Y$ be the inclusion $i(z) = z$.

$p$ is surjective: every $z \in Z$ is $f(x)$ for some $x$, and then $p(x) = z$.
$i$ is injective: $i(z) = i(z')$ means $z = z'$.
Finally $i(p(x)) = f(x)$ for all $x$, so $f = i \circ p$.
-/
