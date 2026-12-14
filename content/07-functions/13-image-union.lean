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
id: functions.image-union
title: Image of a union
new_theorems: Set.image_union
disabled_theorems: Set.image_union
disabled_tactics: simp
---

# Intro

Images preserve unions.
-/

/-- $f[A \cup B] = f[A] \cup f[B]$. -/
theorem functions_image_union {X Y : Type} (f : X → Y) (A B : Set X) :
    f '' (A ∪ B) = f '' A ∪ f '' B := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Try `ext y`, then `constructor`."
  ext y
  constructor
  · hint "Unpack the element of the image. Where can its input come from?"
    hint (hidden := true) "Unpack with `rintro` and `rfl`, then split `hx`."
    hint (hidden := true) "Try `rintro ⟨x, hx, rfl⟩`, then `rcases hx with ha | hb`."
    rintro ⟨x, hx, rfl⟩
    rcases hx with ha | hb
    · hint "Which side of the union is `f x` in?"
      hint (hidden := true) "Try `left`, then `exact ⟨x, ha, rfl⟩`."
      left
      exact ⟨x, ha, rfl⟩
    · hint "And here?"
      hint (hidden := true) "Try `right`, then `exact ⟨x, hb, rfl⟩`."
      right
      exact ⟨x, hb, rfl⟩
  · hint "Can you split and unpack in one step?"
    hint (hidden := true) "`rintro` accepts `|` patterns inside brackets."
    hint (hidden := true) "Try `rintro (⟨x, ha, rfl⟩ | ⟨x, hb, rfl⟩)`."
    rintro (⟨x, ha, rfl⟩ | ⟨x, hb, rfl⟩)
    · hint "What witness, and why is it in `A ∪ B`?"
      hint (hidden := true) "Try `exact ⟨x, Or.inl ha, rfl⟩`."
      exact ⟨x, Or.inl ha, rfl⟩
    · hint "Same again, on the other side."
      hint (hidden := true) "Try `exact ⟨x, Or.inr hb, rfl⟩`."
      exact ⟨x, Or.inr hb, rfl⟩

/-!
# Conclusion

For intersections only $f[A \cap B] \subseteq f[A] \cap f[B]$ holds. A constant `f` with
disjoint nonempty `A` and `B` makes the sides differ.

# On paper

We prove both containments.

($\subseteq$) Let $y \in f[A \cup B]$, so $y = f(x)$ for some $x \in A \cup B$. If $x \in A$ then $y \in f[A]$; if $x \in B$ then $y \in f[B]$. Either way $y \in f[A] \cup f[B]$.

($\supseteq$) Let $y \in f[A] \cup f[B]$. If $y \in f[A]$, then $y = f(x)$ for some $x \in A$; since $A \subseteq A \cup B$, $y \in f[A \cup B]$. The case $y \in f[B]$ is the same with $B$ in place of $A$.
-/
