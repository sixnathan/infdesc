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
id: peano.induction-axiom
title: The induction axiom
new_tactics: induction
---

# Intro

The last Peano axiom is the powerful one. Picture a row of dominoes, one for each natural
number. If the first domino falls, and each falling domino knocks over the next, then every
domino falls.

As a rule of proof: to show a property `P n` for every `n`, it is enough to show

* the **base case** `P 0`, and
* the **induction step**: for every `k`, if `P k` (the **induction hypothesis**) then `P (k + 1)`.

The `induction` tactic applies this rule. For a natural number `a`, `induction a` produces the
two goals; you name the pieces like this:

    induction a with
    | zero => ...
    | succ k ih => ...

In the `succ` case, `k` is the new number and `ih : P k` is the induction hypothesis, and the
goal is `P (k + 1)`.

In this level you prove the induction axiom itself, for an arbitrary property `P`.
-/

/-- If $P(0)$ holds and $P(n) \Rightarrow P(n+1)$ for every $n$, then $P(n)$ holds for every
natural number $n$. -/
theorem peano_induction_axiom (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (n : ℕ) :
    P n := by
  hint "The goal is about an arbitrary `n`. Use the new tactic."
  hint (hidden := true) "Try `induction n with`, then `| zero => ...` and `| succ k ih => ...`."
  induction n with
  | zero =>
    hint "The base case is `P 0`. Look at your hypotheses."
    hint (hidden := true) "Try `exact h0`."
    exact h0
  | succ k ih =>
    hint "The goal is `P (k + 1)`, and `ih : P k`. Which hypothesis gets you across?"
    hint (hidden := true) "The step hypothesis `hs k` turns `P k` into `P (k + 1)`."
    hint (hidden := true) "Try `exact hs k ih`."
    exact hs k ih

/-!
# Conclusion

From now on, whenever a statement is about *every* natural number, ask yourself: can I
check `0`, and can I get from `k` to `k + 1`?
-/
