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
id: gym-images.a-law-about-the-first-map
title: "A law with two maps"
difficulty: 3
tags: images composition injective
needs: injections
---
-/

/-- Let $f : X \to Y$ and $g : Y \to Z$. Then $(g \circ f)[A \cap B] = g[f[A] \cap f[B]]$ holds for all $A, B \subseteq X$ if and only if $f$ is injective. -/
theorem gym_images_a_law_about_the_first_map {X Y Z : Type} (f : X → Y) (g : Y → Z) :
    (∀ A B : Set X, (g ∘ f) '' (A ∩ B) = g '' (f '' A ∩ f '' B)) ↔ Function.Injective f := by
  hint (hidden := true) "Nothing is said about $g$, so it must not matter. For ($\\Rightarrow$) you may choose $A$ and $B$."
  hint (hidden := true) "If $f(a) = f(b)$, take $A = \\{a\\}$ and $B = \\{b\\}$. The right side has a point, so the left side has one, and therefore $A \\cap B$ has one."
  hint (hidden := true) "Try `constructor`, `intro h a b hab`, then `have hz : g (f a) ∈ g '' (f '' {a} ∩ f '' {b}) := …` and `rw [← h] at hz`."
  constructor
  · intro h a b hab
    have hz : g (f a) ∈ g '' (f '' {a} ∩ f '' {b}) :=
      ⟨f a, ⟨⟨a, rfl, rfl⟩, ⟨b, rfl, hab.symm⟩⟩, rfl⟩
    rw [← h] at hz
    obtain ⟨x, ⟨hxa, hxb⟩, -⟩ := hz
    have ha : x = a := hxa
    have hb : x = b := hxb
    rw [← ha, ← hb]
  · intro hf A B
    ext z
    constructor
    · rintro ⟨x, ⟨hA, hB⟩, rfl⟩
      exact ⟨f x, ⟨⟨x, hA, rfl⟩, ⟨x, hB, rfl⟩⟩, rfl⟩
    · rintro ⟨y, ⟨⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩, rfl⟩
      have hab : a = b := hf (hay.trans hby.symm)
      rw [← hab] at hb
      exact ⟨a, ⟨ha, hb⟩, congrArg g hay⟩

/-!
# Conclusion
To get something out of a law for *all* sets, try it on sets with one element.

# On paper
($\Rightarrow$) Let $f(a) = f(b) = y$. Then $y \in f[\{a\}] \cap f[\{b\}]$, so $g(y)$ is in the right side for $A = \{a\}$, $B = \{b\}$. Hence the left side is not empty, so $\{a\} \cap \{b\} \ne \emptyset$, and $a = b$.

($\Leftarrow$) ($\subseteq$) If $z = g(f(x))$ with $x \in A \cap B$, then $f(x) \in f[A] \cap f[B]$.

($\supseteq$) Let $z = g(y)$ with $y = f(a) = f(b)$, $a \in A$, $b \in B$. As $f$ is injective, $a = b \in A \cap B$, and $z = (g \circ f)(a)$.
-/
