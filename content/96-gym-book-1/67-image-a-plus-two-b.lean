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
id: gym-book-1.image-a-plus-two-b
title: "An image in the integers"
difficulty: 2
tags: functions images parity
needs: functions
---

# Intro

`{1} ×ˢ Set.univ` is $\{1\} \times \mathbb{Z}$.
-/

/-- For $f : \mathbb{Z} \times \mathbb{Z} \to \mathbb{Z}$, $f(a, b) = a + 2b$, the image $f[\{1\} \times \mathbb{Z}]$ is the set of odd integers. (Book, Exercise 3.E.13) -/
theorem book1_image_a_plus_two_b : (fun p : ℤ × ℤ ↦ p.1 + 2 * p.2) '' ({1} ×ˢ Set.univ) = {n | Odd n} := by
  hint (hidden := true) "$f(1, b) = 2b + 1$, and every odd number is $2k + 1 = f(1, k)$."
  hint (hidden := true) "Unpack with `rintro ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩`; `ha : a ∈ {1}` is by definition `a = 1`."
  hint (hidden := true) "Try `ext n`, then `constructor`."
  ext n
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩
    have ha' : a = 1 := ha
    rw [ha']
    exact ⟨b, by ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(1, k), ⟨rfl, trivial⟩, by ring⟩

/-!
# On paper
($\subseteq$) An element of the image is $f(1, b) = 1 + 2b = 2b + 1$, which is odd.

($\supseteq$) An odd integer is $2k + 1$ for some $k \in \mathbb{Z}$, and $2k + 1 = f(1, k)$ with $(1, k) \in \{1\} \times \mathbb{Z}$.

So $f[\{1\} \times \mathbb{Z}] = \{n \in \mathbb{Z} \mid n \text{ is odd}\}$.
-/
