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
goal_form: intro h
---

# Intro

**Proof by infinite descent.** If every `n` with property `P` has a *smaller* `m` with property
`P`, then nothing has property `P`. Otherwise you could descend forever, `n > m > ℓ > ⋯`, which
is impossible in `ℕ`.

Once proved, it is in your inventory as `infinite_descent`.
-/

/-- If every $n$ with property $P$ has some $m < n$ with property $P$, then no natural number has property $P$. -/
theorem infinite_descent (P : ℕ → Prop) :
    (∀ n, P n → ∃ m < n, P m) → ∀ n, ¬ P n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Take an arbitrary `n`. Which kind of induction fits?"
  hint (hidden := true) "Introduce `n` and start strong induction."
  hint (hidden := true) "Try `intro n`, then `induction n using Nat.strong_induction_on with` and `| _ n ih =>`."
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "How do you prove a negation?"
    hint (hidden := true) "Assume `hn : P n` and derive `False`."
    hint (hidden := true) "Try `intro hn`."
    intro hn
    hint "What does `h` give you?"
    hint (hidden := true) "Try `obtain ⟨m, hm, hpm⟩ := h n hn`."
    obtain ⟨m, hm, hpm⟩ := h n hn
    hint "`m` is smaller than `n`."
    hint (hidden := true) "Try `exact ih m hm hpm`."
    exact ih m hm hpm

/-!
# Conclusion

Fermat used descent to show that $x^4 + y^4 = z^2$ has no positive solutions: every solution gives a smaller one.

# On paper
Fix $n$; we show $\neg P(n)$ by strong induction on $n$. Assume $\neg P(m)$ for every $m < n$, and suppose $P(n)$. By hypothesis there is some $m < n$ with $P(m)$, contradicting the induction hypothesis. Hence $\neg P(n)$.
-/
