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
id: peano.one-ne-two
title: One is not two
disabled_tactics: omega decide norm_num linarith nlinarith positivity contradiction tauto simp
---

# Intro

Here is something you have believed your whole life: `1 ≠ 2`. Let's prove it from the
axioms alone.

To Lean, `1` is the successor of `0` and `2` is the successor of `1`. So if `1 = 2`, the
injectivity axiom strips a successor from both sides and gives `0 = 1`. And `0 = 1` says `0`
is a successor, which the third axiom forbids.

Lean can see that `1` and `2` are successors without being told, so `Nat.succ.inj` works on
`h : 1 = 2` directly.
-/

/-- $1 \neq 2$, using only the Peano axioms. -/
theorem peano_one_ne_two : (1 : ℕ) ≠ 2 := by
  hint "Start by assuming `h : 1 = 2` with `intro h`."
  intro h
  hint "Strip the successors off: `have h' : 0 = 1 := Nat.succ.inj h`."
  have h' : 0 = 1 := Nat.succ.inj h
  hint "`h'` says `0` is the successor of `0`. Which axiom does that break?"
  hint (hidden := true) "`exact Nat.succ_ne_zero 0 h'.symm`"
  exact Nat.succ_ne_zero 0 h'.symm

/-!
# Conclusion

The same argument shows that any two different numerals are different: peel off successors
until one side reaches `0`. Tactics like `decide` and `norm_num` do this kind of thing
automatically, and from now on you can let them.
-/
