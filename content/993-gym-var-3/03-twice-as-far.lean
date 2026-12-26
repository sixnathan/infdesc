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
tags: pigeonhole iteration
family: The pigeonhole principle
needs: finite-sets
goal_form: intro hx
---
-/

/-- Let $f : X \to X$, where $X$ has $n$ elements, and let $x_0, x_1, x_2, \ldots$ be the sequence in $X$ with $x_{k+1} = f(x_k)$ for every $k$. There is $m \ge 1$ with $x_{2m} = x_m$. -/
theorem var3_twice_as_far (n : ℕ) (f : Fin n → Fin n) (x : ℕ → Fin n) :
    (∀ k, x (k + 1) = f (x k)) → ∃ m, 0 < m ∧ x (2 * m) = x m := by
  hint (hidden := true) "Try `intro hx`."
  intro hx
  hint (hidden := true) "First find any two different times at which the sequence is at the same place. Then what happens afterwards?"
  hint (hidden := true) "From a repetition $x_{i+p} = x_i$ with $p \\ge 1$, every later time $t \\ge i$ satisfies $x_{t+p} = x_t$, hence $x_{t+kp} = x_t$."
  hint (hidden := true) "So any $m \\ge i$ that is a positive multiple of $p$ works, for instance $m = (i+1)p$."
  hint (hidden := true) "Try `obtain ⟨i, p, hp, h⟩ : ∃ i p, 0 < p ∧ x (i + p) = x i`, using `Fintype.exists_ne_map_eq_of_card_lt` on the map `Fin (n + 1) → Fin n`, `i ↦ x i`."
  obtain ⟨i, p, hp, h⟩ : ∃ i p, 0 < p ∧ x (i + p) = x i := by
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (n + 1) => x i) (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    rcases (show (i : ℕ) < j ∨ (j : ℕ) < i by omega) with hlt | hlt
    · exact ⟨i, j - i, by omega, by rw [show (i : ℕ) + (j - i) = j by omega]; exact h.symm⟩
    · exact ⟨j, i - j, by omega, by rw [show (j : ℕ) + (i - j) = i by omega]; exact h⟩
  hint (hidden := true) "Next, by induction on `t`: `have step : ∀ t, x (i + t + p) = x (i + t)`."
  have step : ∀ t, x (i + t + p) = x (i + t) := by
    intro t
    induction t with
    | zero => rw [add_zero]; exact h
    | succ t ih =>
      rw [show i + (t + 1) + p = i + t + p + 1 by ring, hx, ih, ← hx]
      rfl
  hint (hidden := true) "Then, by induction on `k`: `have many : ∀ t k, x (i + t + k * p) = x (i + t)`."
  have many : ∀ t k, x (i + t + k * p) = x (i + t) := by
    intro t k
    induction k with
    | zero => rw [zero_mul, add_zero]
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
The objects are now moments in time and the holes are places. Subtraction is gone, so a collision does not cancel to something at the start of the sequence; instead it propagates forward for ever.

# On paper
The $n + 1$ points $x_0, x_1, \ldots, x_n$ lie in a set with $n$ elements, so two of them coincide: there are $i \ge 0$ and $p \ge 1$ with $x_{i+p} = x_i$.

For every $t \ge i$ we have $x_{t+p} = x_t$, by induction on $t$: the case $t = i$ is the repetition, and if $x_{t+p} = x_t$ then $x_{t+1+p} = f(x_{t+p}) = f(x_t) = x_{t+1}$. By induction on $k$, $x_{t+kp} = x_t$ for all $k \ge 0$ and $t \ge i$: the case $k = 0$ is trivial, and
$$x_{t+(k+1)p} = x_{(t+kp)+p} = x_{t+kp} = x_t,$$
because $t + kp \ge i$.

Let $m = (i+1)p$. Since $p \ge 1$, we have $m \ge i + 1 > i$, so in particular $m \ge 1$. Take $t = m$ and $k = i + 1$, so that $kp = m$. Then $x_{2m} = x_{m + m} = x_m$.
-/
