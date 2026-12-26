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
id: modular.modeq-pow
title: Powers
new_theorems: Int.ModEq.pow
disabled_theorems: Int.ModEq.pow
disabled_tactics: simp
goal_form: intro h k
---

# Intro

Multiplying a congruence by itself, again and again, gives powers.
-/

/-- If $a \equiv b \pmod n$ then $a^k \equiv b^k \pmod n$ for all $k \in \mathbb{N}$. -/
theorem modular_modeq_pow (n a b : ℤ) :
    a ≡ b [ZMOD n] → ∀ k : ℕ, a ^ k ≡ b ^ k [ZMOD n] := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h k`."
  intro h k
  hint "The claim is about every natural number `k`."
  hint (hidden := true) "Try `induction k with | zero => … | succ k ih => …`."
  induction k with
  | zero =>
    hint "What are `a ^ 0` and `b ^ 0`?"
    hint (hidden := true) "Try `rw [pow_zero, pow_zero]`."
    rw [pow_zero, pow_zero]
  | succ k ih =>
    hint "Split one factor off each power."
    hint (hidden := true) "Try `rw [pow_succ, pow_succ]`."
    rw [pow_succ, pow_succ]
    hint "Combine `ih` with `h`."
    hint (hidden := true) "Try `exact ih.mul h`."
    exact ih.mul h

/-!
# Conclusion

In the base case `rw` closed `1 ≡ 1 [ZMOD n]` by itself: after rewriting, it tries `rfl`.

# On paper

We use induction on $k$. For $k = 0$ both sides are $1$, and $1 \equiv 1$ by reflexivity.

Suppose $a^k \equiv b^k$ (mod $n$). Multiplying this congruence by $a \equiv b$ (mod $n$), which
is allowed by the previous level, gives $a^{k+1} = a^k a \equiv b^k b = b^{k+1}$ (mod $n$).
-/
