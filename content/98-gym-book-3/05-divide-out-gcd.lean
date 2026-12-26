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
id: gym-book-3.divide-out-gcd
title: "Dividing out the gcd"
difficulty: 2
tags: gcd number-theory
needs: division
goal_form: intro hd hpos ha hb
---
-/

/-- Let $a, b \in \mathbb{N}$ with $d = \gcd(a, b) > 0$, and write $a = d a'$ and $b = d b'$. Then $a'$ and $b'$ are coprime. (Book, Exercise 7.1.33, for natural numbers) -/
theorem book3_divide_out_gcd (a b d a' b' : ℕ) :
    d = Nat.gcd a b → 0 < d → a = d * a' → b = d * b' → Nat.Coprime a' b' := by
  hint (hidden := true) "Try `intro hd hpos ha hb`."
  intro hd hpos ha hb
  hint (hidden := true) "A fact not met in the story: `Nat.eq_of_mul_eq_mul_left : 0 < a → a * b = a * c → b = c`."
  hint (hidden := true) "Let $g = \\gcd(a', b')$. Then $dg$ divides $a$ and $b$, so it divides $d$; cancelling $d$ leaves $g \\mid 1$."
  hint (hidden := true) "Try `have h1 : d * Nat.gcd a' b' ∣ a := by`, then take a witness `m` from `Nat.gcd_dvd_left a' b'`."
  have h1 : d * Nat.gcd a' b' ∣ a := by
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_left a' b'
    rw [ha]
    exact ⟨m, by rw [mul_assoc, ← hm]⟩
  have h2 : d * Nat.gcd a' b' ∣ b := by
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_right a' b'
    rw [hb]
    exact ⟨m, by rw [mul_assoc, ← hm]⟩
  hint (hidden := true) "Try `have h3 : d * Nat.gcd a' b' ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2`, then `rw [← hd] at h3`."
  have h3 : d * Nat.gcd a' b' ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
  rw [← hd] at h3
  hint (hidden := true) "Try `obtain ⟨k, hk⟩ := h3`."
  obtain ⟨k, hk⟩ := h3
  hint (hidden := true) "Try `have e : Nat.gcd a' b' * k = 1 := Nat.eq_of_mul_eq_mul_left hpos (by rw [← mul_assoc, ← hk, mul_one])`."
  have e : Nat.gcd a' b' * k = 1 := Nat.eq_of_mul_eq_mul_left hpos (by rw [← mul_assoc, ← hk, mul_one])
  hint (hidden := true) "Try `unfold Nat.Coprime`, then `exact Nat.dvd_one.mp ⟨k, e.symm⟩`."
  unfold Nat.Coprime
  exact Nat.dvd_one.mp ⟨k, e.symm⟩

/-!
# On paper
Let $g = \gcd(a', b')$. Since $g \mid a'$ and $g \mid b'$, we get $dg \mid da' = a$ and $dg \mid db' = b$, so $dg$
divides $\gcd(a, b) = d$, say $d = dgk$. Cancelling $d > 0$ gives $gk = 1$, so $g \mid 1$ and $g = 1$: $a'$ and $b'$ are coprime.
-/
