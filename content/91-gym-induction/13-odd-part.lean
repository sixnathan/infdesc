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
id: gym-induction.odd-part
title: A power of two times an odd number
difficulty: 2
tags: strong-induction
needs: strong-induction
goal_form: intro hn
---
-/

/-- Every $n \ge 1$ can be written as $n = 2^k(2m+1)$ for some $k, m \in \mathbb{N}$. -/
theorem gym_induction_odd_part (n : ℕ) :
    1 ≤ n → ∃ k m : ℕ, n = 2 ^ k * (2 * m + 1) := by
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint (hidden := true) "Strong induction: if $n$ is even, $n = 2a$ with $1 \\le a < n$; if $n$ is odd, take $k = 0$."
  hint (hidden := true) "Inside the induction, split with `Nat.even_or_odd n`."
  hint (hidden := true) "Try `induction n using Nat.strong_induction_on with | _ n ih => ...`."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨a, ha⟩ | ⟨m, hm⟩
    · obtain ⟨k, m, h⟩ := ih a (by omega) (by omega)
      use k + 1, m
      rw [ha, h]
      ring
    · use 0, m
      omega

/-!
# On paper
By strong induction on $n \ge 1$. If $n$ is odd, $n = 2m + 1 = 2^0(2m+1)$. If $n$ is even, $n = 2a$ with $1 \le a < n$ (as $n \ge 1$). By the hypothesis for $a$, $a = 2^k(2m+1)$, so $n = 2^{k+1}(2m+1)$. Ordinary induction would not do: the step goes from $n$ to $n/2$, not to $n - 1$.
-/
