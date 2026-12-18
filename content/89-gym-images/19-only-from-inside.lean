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
id: gym-images.only-from-inside
title: "Only from inside"
difficulty: 3
tags: functions images preimages composition quantifiers
---
-/

/-- The points of `Y` that are hit from inside `A` only (or not at all). -/
def onlyFrom {X Y : Type} (f : X → Y) (A : Set X) : Set Y := {y | ∀ x, f x = y → x ∈ A}

/-- For $f : X \to Y$ and $A \subseteq X$ let $f_*(A)$ be the set of all $y \in Y$ such that *every* $x$ with $f(x) = y$ is in $A$. Then (1) $B \subseteq f_*(A)$ if and only if $f^{-1}[B] \subseteq A$, and (2) $(g \circ f)_*(A) = g_*(f_*(A))$ for $g : Y \to Z$. -/
theorem gym_images_only_from_inside {X Y Z : Type} (f : X → Y) (g : Y → Z) (A : Set X) (B : Set Y) :
    (B ⊆ onlyFrom f A ↔ f ⁻¹' B ⊆ A) ∧ onlyFrom (g ∘ f) A = onlyFrom g (onlyFrom f A) := by
  hint (hidden := true) "`y ∈ onlyFrom f A` is the statement `∀ x, f x = y → x ∈ A`. You can use `exact` and `intro` with it directly."
  hint (hidden := true) "(2) is the rule for the image of a composite with \"there is\" replaced by \"for all\". Going left to right, you get a $y$ with $g(y) = z$ and then an $x$ with $f(x) = y$."
  hint (hidden := true) "Try `constructor`, `constructor`, `intro h x hx`, `exact h hx x rfl`."
  constructor
  · constructor
    · intro h x hx
      exact h hx x rfl
    · intro h y hy x hx
      apply h
      show f x ∈ B
      rw [hx]
      exact hy
  · ext z
    constructor
    · intro h y hy x hx
      apply h x
      show g (f x) = z
      rw [hx, hy]
    · intro h x hx
      exact h (f x) hx x rfl

/-!
# Conclusion
$f_*(A)$ and $f[A]$ are partners: $f[A] \subseteq B \iff A \subseteq f^{-1}[B]$ is the same law on the other side.

# On paper
(1) ($\Rightarrow$) Let $f(x) \in B \subseteq f_*(A)$. Every point with the value $f(x)$ is in $A$, so $x \in A$.

($\Leftarrow$) Let $y \in B$ and $f(x) = y$. Then $x \in f^{-1}[B] \subseteq A$. So $y \in f_*(A)$. (2) ($\subseteq$) Let $z \in (g \circ f)_*(A)$, $g(y) = z$ and $f(x) = y$. Then $g(f(x)) = z$, so $x \in A$. This shows $y \in f_*(A)$, and so $z \in g_*(f_*(A))$.

($\supseteq$) Let $z \in g_*(f_*(A))$ and $g(f(x)) = z$. Then $f(x) \in f_*(A)$, and since $x$ has the value $f(x)$, $x \in A$.
-/
