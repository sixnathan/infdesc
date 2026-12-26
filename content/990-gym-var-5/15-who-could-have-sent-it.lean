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
id: gym-var-5.who-could-have-sent-it
title: "Who could have sent it"
difficulty: 3
tags: relations sets
family: One witness for both
needs: relations
---
-/

/-- Everything that is related to some element of `B`. -/
def back {X Y : Type} (R : X → Y → Prop) (B : Set Y) : Set X := {x | ∃ y ∈ B, R x y}

/-- For a relation $R$ between $X$ and $Y$ and $B \subseteq Y$, let $R^{-}[B]$ be the set of all $x$ with $R(x, y)$ for some $y \in B$. Then $R^{-}[B \cap C] = R^{-}[B] \cap R^{-}[C]$ holds for all $B, C \subseteq Y$ if and only if every $x$ is related to at most one $y$. -/
theorem var5_who_could_have_sent_it {X Y : Type} (R : X → Y → Prop) :
    (∀ B C : Set Y, back R (B ∩ C) = back R B ∩ back R C) ↔ ∀ x y z, R x y → R x z → y = z := by
  hint (hidden := true) "($\\Rightarrow$) You know $R(x, y)$ and $R(x, z)$ and may choose $B$ and $C$."
  hint (hidden := true) "$B = \\{y\\}$, $C = \\{z\\}$. Show that $x$ is in the right side."
  hint (hidden := true) "Try `constructor`, `intro h x y z hy hz`, `have m : x ∈ back R {y} ∩ back R {z} := ⟨⟨y, rfl, hy⟩, ⟨z, rfl, hz⟩⟩`."
  constructor
  · intro h x y z hy hz
    have m : x ∈ back R {y} ∩ back R {z} := ⟨⟨y, rfl, hy⟩, ⟨z, rfl, hz⟩⟩
    rw [← h] at m
    obtain ⟨w, ⟨h1, h2⟩, _⟩ := m
    have a : w = y := h1
    have b : w = z := h2
    rw [← a, ← b]
  · intro h B C
    ext x
    constructor
    · rintro ⟨y, ⟨hB, hC⟩, hy⟩
      exact ⟨⟨y, hB, hy⟩, ⟨y, hC, hy⟩⟩
    · rintro ⟨⟨y, hB, hy⟩, ⟨z, hC, hz⟩⟩
      have e : y = z := h x y z hy hz
      rw [← e] at hC
      exact ⟨y, ⟨hB, hC⟩, hy⟩

/-!
# Conclusion
This is why preimages under *functions* respect intersections without any assumption: a function has only one value at $x$.

# On paper
($\Rightarrow$) Let $R(x,y)$ and $R(x,z)$. Then $x \in R^-[\{y\}] \cap R^-[\{z\}] = R^-[\{y\} \cap \{z\}]$, so $\{y\} \cap \{z\}$ has an element and $y = z$.

($\Leftarrow$) ($\subseteq$) is clear.

($\supseteq$) Let $R(x, y)$ with $y \in B$ and $R(x, z)$ with $z \in C$. Then $y = z \in B \cap C$.
-/
