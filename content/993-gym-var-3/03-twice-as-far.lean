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
id: gym-var-3.twice-as-far
title: Twice as far
difficulty: 3
tags: pigeonhole functions iteration
family: The pigeonhole principle
---

# Intro
$f^m$ means $f$ applied $m$ times; in Lean it is `f^[m]`. `Function.iterate_add_apply` says `f^[m + n] x = f^[m] (f^[n] x)`.
-/

/-- Let $f : X \to X$, where $X$ has $n$ elements, and let $x \in X$. There is $m \ge 1$ with $f^{2m}(x) = f^m(x)$. -/
theorem var3_twice_as_far (n : ℕ) (f : Fin n → Fin n) (x : Fin n) :
    ∃ m, 0 < m ∧ f^[2 * m] x = f^[m] x := by
  hint (hidden := true) "First find any two different times at which the orbit $x, f(x), f^2(x), \\ldots$ is at the same place. Then what happens afterwards?"
  hint (hidden := true) "From a repetition $f^{i+p}(x) = f^i(x)$ with $p \\ge 1$, every later time $t \\ge i$ satisfies $f^{t+p}(x) = f^t(x)$, hence $f^{t+kp}(x) = f^t(x)$."
  hint (hidden := true) "So any $m \\ge i$ that is a positive multiple of $p$ works, for instance $m = (i+1)p$."
  hint (hidden := true) "Try `obtain ⟨i, p, hp, h⟩ : ∃ i p, 0 < p ∧ f^[i + p] x = f^[i] x := by ...`, using `Fintype.exists_ne_map_eq_of_card_lt` on the map `Fin (n + 1) → Fin n`, `i ↦ f^[i] x`."
  obtain ⟨i, p, hp, h⟩ : ∃ i p, 0 < p ∧ f^[i + p] x = f^[i] x := by
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (n + 1) => f^[(i : ℕ)] x) (by simp)
    have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, j - i, by omega, by rw [show (i : ℕ) + (j - i) = j by omega]; exact h.symm⟩
    · exact ⟨j, i - j, by omega, by rw [show (j : ℕ) + (i - j) = i by omega]; exact h⟩
  have step : ∀ t, f^[i + t + p] x = f^[i + t] x := by
    intro t
    rw [show i + t + p = t + (i + p) by omega, Function.iterate_add_apply, h,
      ← Function.iterate_add_apply, show t + i = i + t by omega]
  have many : ∀ t k, f^[i + t + k * p] x = f^[i + t] x := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i + t + (k + 1) * p = i + (t + k * p) + p by ring, step,
        show i + (t + k * p) = i + t + k * p by ring, ih]
  have hge : i ≤ (i + 1) * p := by nlinarith
  refine ⟨(i + 1) * p, by positivity, ?_⟩
  have := many ((i + 1) * p - i) (i + 1)
  rw [show i + ((i + 1) * p - i) = (i + 1) * p by omega] at this
  rw [two_mul]
  exact this

/-!
# Conclusion
The objects are now moments in time and the boxes are places. Subtraction is gone, so a collision does not cancel to something at the start of the orbit; instead it propagates forward for ever.

# On paper
The $n + 1$ points $x, f(x), \ldots, f^n(x)$ lie in a set with $n$ elements, so two of them coincide: there are $i \ge 0$ and $p \ge 1$ with $f^{i+p}(x) = f^i(x)$.

Let $t \ge i$. Applying $f^{t-i}$ to both sides gives $f^{t+p}(x) = f^t(x)$. By induction on $k$, $f^{t+kp}(x) = f^t(x)$ for all $k \ge 0$: the case $k = 0$ is trivial, and
$$f^{t+(k+1)p}(x) = f^{(t+kp)+p}(x) = f^{t+kp}(x) = f^t(x),$$
because $t + kp \ge i$.

Let $m = (i+1)p$. Since $p \ge 1$, we have $m \ge i + 1 > i$, so in particular $m \ge 1$. Take $t = m$ and $k = i + 1$, so that $kp = m$. Then $f^{2m}(x) = f^{m + m}(x) = f^m(x)$.
-/
