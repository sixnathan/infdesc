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
id: gym-book-2.rational-difference
title: Two descriptions of one relation
difficulty: 2
tags: relations rationals
needs: relations countable inequalities
---
-/

/-- Let $R$ and $S$ be the relations on $\mathbb{R}$ given by $a \mathrel{R} b \iff b - a \in \mathbb{Q}$ and $a \mathrel{S} b \iff \exists n \in \mathbb{Z},\ n \ne 0 \wedge n(b - a) \in \mathbb{Z}$. Then $R = S$. (Book, Exercise 5.1.6) -/
theorem gym_book2_rational_difference :
    (fun a b : ℝ => ∃ q : ℚ, b - a = q) =
      (fun a b : ℝ => ∃ n : ℤ, n ≠ 0 ∧ ∃ m : ℤ, (n : ℝ) * (b - a) = m) := by
  hint (hidden := true) "Show the two conditions are equivalent for every $a, b$. If $b - a = q = p/d$ with $d \\ge 1$, take $n = d$; conversely $b - a = m/n$, a rational."
  hint (hidden := true) "Try `ext a b` and then `constructor`. For `q : ℚ`, `have e : ((q.num / q.den : ℚ) : ℝ) = q := by rw [Rat.num_div_den]` and `push_cast at e` writes `q` in `ℝ` as a fraction."
  hint (hidden := true) "Denominators: `positivity` proves `(q.den : ℝ) ≠ 0`. For the converse, `use (m / n : ℚ)`, `push_cast`, `rw [← hm]` and `field_simp`."
  ext a b
  constructor
  · rintro ⟨q, hq⟩
    have e : ((q.num / q.den : ℚ) : ℝ) = q := by rw [Rat.num_div_den]
    push_cast at e
    have hd : (q.den : ℝ) ≠ 0 := by positivity
    use q.den
    constructor
    · positivity
    · use q.num
      rw [hq, ← e]
      push_cast
      field_simp
  · rintro ⟨n, hn, m, hm⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    use (m / n : ℚ)
    push_cast
    rw [← hm]
    field_simp

/-!
# On paper
Let $a, b \in \mathbb{R}$. If $b - a = q \in \mathbb{Q}$, write $q = p/d$ with $p \in \mathbb{Z}$ and $d \ge 1$; then $n = d \ne 0$ and $n(b - a) = p \in \mathbb{Z}$, so $a \mathrel{S} b$. Conversely, if $n \ne 0$ and $n(b - a) = m \in \mathbb{Z}$, then $b - a = m/n \in \mathbb{Q}$, so $a \mathrel{R} b$. Thus $R$ and $S$ relate the same pairs, so $R = S$.
-/
