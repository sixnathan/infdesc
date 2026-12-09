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
id: strong-induction.infinite-descent
title: Infinite descent
provides: true
---

# Intro

**Proof by infinite descent.** Suppose that whenever some `n` has property `P`, a *smaller*
number also has property `P`. Then nothing has property `P`: otherwise you could descend
forever, `n > m > ℓ > ⋯`, through the natural numbers, which is impossible.

Prove it with strong induction. Once proved, it is available as `infinite_descent`, and it
will knock out the boss.
-/

/-- If every $n$ with property $P$ has some $m < n$ with property $P$, then no natural number
has property $P$. -/
theorem infinite_descent (P : ℕ → Prop) (h : ∀ n, P n → ∃ m < n, P m) : ∀ n, ¬ P n := by
  hint "Introduce `n` and start strong induction."
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "Assume `hn : P n`, and get a smaller witness from `h`."
    intro hn
    hint (hidden := true) "`obtain ⟨m, hm, hpm⟩ := h n hn`"
    obtain ⟨m, hm, hpm⟩ := h n hn
    hint (hidden := true) "`exact ih m hm hpm`"
    exact ih m hm hpm

/-!
# Conclusion

Fermat used this method to show, among other things, that $x^4 + y^4 = z^2$ has no solution
in positive integers. To use it, define `P` as "is part of a solution" and show that every
solution produces a smaller one.
-/
