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

Addition can be *cancelled*. `plus_eq_add` is disabled here: work from the axioms and the
lemmas about `plus`.

```
rw [plus_comm] at h
```

rewrites in the hypothesis `h` instead of the goal.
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
  hint "Induct on which variable? Introduce the hypothesis before or after?"
  hint (hidden := true) "Induct on `m` first, so `ih` is still an implication."
  hint (hidden := true) "Try `induction m with | zero => ... | succ j ih => ...`."
  induction m with
  | zero =>
    hint "Introduce the hypothesis."
    hint (hidden := true) "Try `intro h`."
    intro h
    hint "Simplify `h`. What do you know about adding `0`?"
    hint (hidden := true) "Rewrite `h` with `zero_plus`, twice."
    hint (hidden := true) "Try `rw [zero_plus, zero_plus] at h` and then `exact h`."
    rw [zero_plus, zero_plus] at h
    exact h
  | succ j ih =>
    hint "Here `ih` is an implication. Introduce the new hypothesis."
    hint (hidden := true) "Try `intro h`."
    intro h
    hint "Which lemma deals with a successor in the first argument?"
    hint (hidden := true) "Use `succ_plus` on both sides of `h`."
    hint (hidden := true) "Try `rw [succ_plus, succ_plus] at h`."
    rw [succ_plus, succ_plus] at h
    hint "Which axiom removes the `+ 1` from both sides?"
    hint (hidden := true) "`Nat.succ.inj h` is what `ih` needs."
    hint (hidden := true) "Try `exact ih (Nat.succ.inj h)`."
    exact ih (Nat.succ.inj h)

/-!
# Conclusion

Arithmetic from the ground up: the axioms gave the base and the cancellation step, recursion gave `plus`, and induction proved its laws.

# On paper

Write $s(n)$ for the successor of $n$. Fix $n$ and $k$, and prove by induction on $m$ that $m + n = m + k$ implies $n = k$.

Base case: if $0 + n = 0 + k$, then $n = k$, since $0 + x = x$ for every $x$.

Induction step: suppose the implication holds for $j$, and that $s(j) + n = s(j) + k$. Since $s(j) + x = s(j + x)$ for every $x$, this says $s(j + n) = s(j + k)$. By injectivity of the successor function, $j + n = j + k$, so $n = k$ by the induction hypothesis.
-/
