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
id: gym-book-1.disjoint-open-intervals
title: "Disjoint open intervals"
difficulty: 3
tags: sets intervals
needs: sets numbers
goal_form: intro hab hcd
---
-/

/-- Let $a < b$ and $c < d$ be reals. The open intervals $(a, b)$ and $(c, d)$ are disjoint if and only if $b \le c$ or $d \le a$. (Book, Exercise 2.2.12) -/
theorem book1_disjoint_open_intervals (a b c d : ℝ) :
    a < b → c < d → (Set.Ioo a b ∩ Set.Ioo c d = ∅ ↔ b ≤ c ∨ d ≤ a) := by
  hint (hidden := true) "Try `intro hab hcd`."
  intro hab hcd
  hint (hidden := true) "($\\Rightarrow$) If $c < b$ and $a < d$, then $\\max(a, c) < \\min(b, d)$ and their midpoint lies in both intervals."
  hint (hidden := true) "`max_lt_iff` and `lt_min_iff` turn $\\max(a,c) < \\min(b,d)$ into four inequalities; `le_max_left` etc. give the rest to `linarith`."
  hint (hidden := true) "Try `constructor`, then in the first part `intro h`, `by_contra hc`, `push Not at hc`."
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h5 : max a c < min b d := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hab, hc.2⟩, ⟨hc.1, hcd⟩⟩
    have h1 := le_max_left a c
    have h2 := le_max_right a c
    have h3 := min_le_left b d
    have h4 := min_le_right b d
    have hm : (max a c + min b d) / 2 ∈ Set.Ioo a b ∩ Set.Ioo c d :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [h] at hm
    exact hm
  · intro h
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      rcases h with h | h <;> linarith
    · intro hx
      exact absurd hx (Set.notMem_empty x)

/-!
# On paper
($\Leftarrow$) If $b \le c$, an $x$ in both intervals would satisfy $x < b \le c < x$; if $d \le a$, then $x < d \le a < x$. Either way the intersection is empty.

($\Rightarrow$) Suppose neither holds: $c < b$ and $a < d$. Let $m = \max(a, c)$ and $M = \min(b, d)$. All four of $a < b$, $a < d$, $c < b$, $c < d$ hold, so $m < M$. The midpoint $t = \frac{m + M}{2}$ satisfies $a \le m < t < M \le b$ and $c \le m < t < M \le d$, so $t$ lies in both intervals, contradicting disjointness.
-/
