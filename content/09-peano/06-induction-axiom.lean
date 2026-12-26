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
goal_form: intro h0 hs n
---

# Intro

The last Peano axiom, *induction*: to prove `P n` for every `n`, prove the *base case* `P 0`
and the *induction step* `P k → P (k + 1)` for every `k`. The first domino falls, each
knocks over the next, so all fall.

```
induction a with
| zero => ...
| succ b hb => ...
```

In the `succ` case, `hb : P b` is the *induction hypothesis*.
-/

/-- If $P(0)$ holds and $P(n) \Rightarrow P(n+1)$ for every $n$, then $P(n)$ holds for every
natural number $n$. -/
theorem peano_induction_axiom (P : ℕ → Prop) :
    P 0 → (∀ k, P k → P (k + 1)) → ∀ n : ℕ, P n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h0 hs n`."
  intro h0 hs n
  hint "The goal is about an arbitrary `n`. Use the new tactic."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "The base case is `P 0`. Look at your hypotheses."
    hint (hidden := true) "Try `exact h0`."
    exact h0
  | succ k ih =>
    hint "You have `ih : P k`. Which hypothesis gets you to `P (k + 1)`?"
    hint (hidden := true) "`hs k` turns `P k` into `P (k + 1)`."
    hint (hidden := true) "Try `exact hs k ih`."
    exact hs k ih

/-!
# Conclusion

Lean does not assume induction as an axiom. It comes with the way `ℕ` is defined, and the `induction` tactic uses it.

# On paper

Let $A = \{ n \in \mathbb{N} \mid P(n) \}$. By hypothesis $0 \in A$, and whenever $k \in A$ we have $P(k)$, hence $P(k + 1)$, so $k + 1 \in A$. By the induction axiom, $A = \mathbb{N}$. So $P(n)$ holds for every natural number $n$.
-/
