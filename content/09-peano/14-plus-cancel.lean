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
id: peano.plus-cancel
title: "Boss: cancellation"
new_theorems: Peano.plus_comm
disabled_tactics: omega decide norm_num linarith nlinarith positivity simp unfold
disabled_theorems: Peano.plus_eq_add
---

# Intro

Final challenge of the world: prove that addition can be **cancelled**.

    plus m n = plus m k → n = k

You are not allowed to translate to Lean's `+` this time (`plus_eq_add` is disabled). Do it
from the axioms and the lemmas about `plus`.

A plan: induct on `m`, and only then introduce the hypothesis.

* Base case: rewrite the hypothesis with `zero_plus` (twice). Writing `rw [...] at h` rewrites
  in `h` instead of the goal.
* Step: in the hypothesis `plus (j + 1) n = plus (j + 1) k`, move the successors outside with
  `succ_plus`. Then a Peano axiom strips them off, and the induction hypothesis applies.
-/

/-- Addition built from the successor function, by recursion on the second argument:
`plus m 0 = m` and `plus m (n + 1) = plus m n + 1`. -/
def Peano.plus : ℕ → ℕ → ℕ
  | m, 0 => m
  | m, n + 1 => Peano.plus m n + 1

lemma Peano.plus_zero (m : ℕ) : Peano.plus m 0 = m := rfl

lemma Peano.plus_succ (m n : ℕ) : Peano.plus m (n + 1) = Peano.plus m n + 1 := rfl

open Peano

lemma Peano.zero_plus (n : ℕ) : plus 0 n = n := by
  induction n with
  | zero => rw [plus_zero]
  | succ k ih => rw [plus_succ, ih]

lemma Peano.succ_plus (m n : ℕ) : plus (m + 1) n = plus m n + 1 := by
  induction n with
  | zero => rw [plus_zero, plus_zero]
  | succ k ih => rw [plus_succ, ih, plus_succ]

lemma Peano.plus_comm (m n : ℕ) : plus m n = plus n m := by
  induction n with
  | zero => rw [plus_zero, zero_plus]
  | succ k ih => rw [plus_succ, succ_plus, ih]

lemma Peano.plus_eq_add (m n : ℕ) : plus m n = m + n := by
  induction n with
  | zero => rw [plus_zero]; rfl
  | succ k ih => rw [plus_succ, ih]; rfl

/-- Addition is cancellative: if $m + n = m + k$ then $n = k$. -/
theorem peano_plus_cancel (m n k : ℕ) : plus m n = plus m k → n = k := by
  hint "Start with `induction m with | zero => ... | succ j ih => ...`, before introducing the
    hypothesis."
  induction m with
  | zero =>
    hint "Introduce the hypothesis with `intro h`, then simplify it with `zero_plus`."
    intro h
    hint (hidden := true) "`rw [zero_plus, zero_plus] at h` and then `exact h`."
    rw [zero_plus, zero_plus] at h
    exact h
  | succ j ih =>
    hint "Here `ih : plus j n = plus j k → n = k`. Introduce the new hypothesis with `intro h`."
    intro h
    hint "Move the successors out of the first argument: `rw [succ_plus, succ_plus] at h`."
    rw [succ_plus, succ_plus] at h
    hint "Now `h : plus j n + 1 = plus j k + 1`. Which axiom removes the `+ 1`? Then feed the
      result to `ih`."
    hint (hidden := true) "`exact ih (Nat.succ.inj h)`"
    exact ih (Nat.succ.inj h)

/-!
# Conclusion

You have built arithmetic from the ground up: the successor axioms gave the base and the
cancellation step, recursion gave `plus`, and induction proved its laws.

That is the end of the foundations. In the next world, induction becomes a tool for proving
facts about sums, factorials and binomial coefficients, using all the algebra Lean knows.
-/
