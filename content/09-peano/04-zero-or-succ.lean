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

Every natural number is built by the rules: it is either `0`, or the successor of some
number. That gives a way to argue: **split into the two cases**.

The tactic `cases a` does exactly that, for a natural number `a`. It replaces the one goal by
two:

* the `zero` case, where `a` has been replaced by `0`;
* the `succ` case, where `a` has been replaced by `b + 1` for a new number `b`.

The tidy way to write it names the new number and handles each case under its own label:

    cases a with
    | zero => ...
    | succ b => ...

Each `...` is a tactic proof (several lines are fine, indented below the `=>`).
-/

/-- Every natural number is either $0$ or $m + 1$ for some $m$. -/
theorem peano_zero_or_succ (n : ℕ) : n = 0 ∨ ∃ m, n = m + 1 := by
  hint "Every natural number is either `0` or a successor."
  hint (hidden := true) "Split on what `n` can be, with the new tactic `cases`."
  hint (hidden := true) "Try `cases n with` and then the two cases `| zero => ...` and
    `| succ m => ...`."
  cases n with
  | zero =>
    hint "Here `n` is `0`. Which side of the `∨` holds?"
    hint (hidden := true) "Try `left` and then `rfl`."
    left
    rfl
  | succ m =>
    hint "Here `n` is `m + 1`. Which side of the `∨` can you prove now?"
    hint (hidden := true) "The right side, with witness `m`."
    hint (hidden := true) "Try `right` and then `use m`."
    right
    use m

/-!
# Conclusion

`cases` is the tactic for "a natural number is either zero or a successor". It works for
other types too: on a hypothesis `h : P ∨ Q`, `cases h` splits into the two possibilities,
much like `rcases`.
-/
