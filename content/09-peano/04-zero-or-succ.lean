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
id: peano.zero-or-succ
title: Zero or a successor
new_tactics: cases
disabled_tactics: omega
---

# Intro

Every natural number is `0` or the successor of some number, so a proof can split into those
two cases.

```
cases a with
| zero => ...
| succ b => ...
```

In the `succ` case `a` becomes `b + 1`. Each `...` is a tactic proof, indented below its `=>`.
-/

/-- Every natural number is either $0$ or $m + 1$ for some $m$. -/
theorem peano_zero_or_succ (n : ℕ) : n = 0 ∨ ∃ m, n = m + 1 := by
  hint "Every natural number is either `0` or a successor."
  hint (hidden := true) "Split on what `n` can be, with `cases`."
  hint (hidden := true) "Try `cases n with | zero => ... | succ m => ...`."
  cases n with
  | zero =>
    hint "Here `n` is `0`. Which side of the `∨` holds?"
    hint (hidden := true) "Try `left` and then `rfl`."
    left
    rfl
  | succ m =>
    hint "Here `n` is `m + 1`. Which side can you prove now?"
    hint (hidden := true) "The right side, with witness `m`."
    hint (hidden := true) "Try `right` and then `use m`."
    right
    use m

/-!
# Conclusion

`cases` works on other types too: on `h : P ∨ Q` it splits into the two possibilities, much like `rcases`.

# On paper

We use induction on $n$, with the statement "$n = 0$ or $n = m + 1$ for some $m$".

Base case: if $n = 0$, the first alternative holds.

Induction step: the number $k + 1$ satisfies the second alternative with $m = k$. (The induction hypothesis is not needed.)

Hence every natural number is $0$ or a successor.
-/
