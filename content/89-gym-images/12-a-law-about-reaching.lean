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
id: gym-images.a-law-about-reaching
title: "Pulling back first"
difficulty: 3
tags: functions images preimages composition surjective
---
-/

/-- Let $f : X \to Y$ and $g : Y \to Z$. Then $(g \circ f)[f^{-1}[B]] = g[B]$ holds for all $B \subseteq Y$ if and only if for every $y \in Y$ there is $x \in X$ with $f(x) = y$. -/
theorem gym_images_a_law_about_reaching {X Y Z : Type} (f : X → Y) (g : Y → Z) :
    (∀ B : Set Y, (g ∘ f) '' (f ⁻¹' B) = g '' B) ↔ Function.Surjective f := by
  hint (hidden := true) "For ($\\Rightarrow$), choose a $B$ for which a point of the left side tells you about $y$ itself, not just about $g(y)$."
  hint (hidden := true) "Take $B = \\{y\\}$. A witness for the left side is an $x$ with $f(x) \\in \\{y\\}$."
  hint (hidden := true) "Try `constructor`, `intro h y`, `have hy : g y ∈ g '' {y} := ⟨y, rfl, rfl⟩`, `rw [← h] at hy`."
  constructor
  · intro h y
    have hy : g y ∈ g '' {y} := ⟨y, rfl, rfl⟩
    rw [← h] at hy
    obtain ⟨x, hx, -⟩ := hy
    exact ⟨x, hx⟩
  · intro hf B
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨x, hy, rfl⟩

/-!
# Conclusion
$g$ may forget almost everything, but the witness $x$ still remembers which $y$ it came from.

# On paper
($\Rightarrow$) Let $y \in Y$ and $B = \{y\}$. Then $g(y) \in g[B] = (g \circ f)[f^{-1}[\{y\}]]$, so $f^{-1}[\{y\}]$ is not empty: some $x$ has $f(x) = y$.

($\Leftarrow$) ($\subseteq$) If $z = g(f(x))$ with $f(x) \in B$, then $z \in g[B]$.

($\supseteq$) Let $z = g(y)$ with $y \in B$. Choose $x$ with $f(x) = y$. Then $x \in f^{-1}[B]$ and $(g \circ f)(x) = z$.
-/
