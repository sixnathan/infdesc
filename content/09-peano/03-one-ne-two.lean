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

To Lean, `1` is the successor of `0` and `2` is the successor of `1`. It sees a numeral as a
successor without being told, so `Nat.succ.inj` works on an equation between numerals directly.
-/

/-- $1 \neq 2$, using only the Peano axioms. -/
theorem peano_one_ne_two : (1 : ℕ) ≠ 2 := by
  hint "A `≠` goal is an implication in disguise."
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "`h` equates two successors. Which axiom applies?"
  hint (hidden := true) "Injectivity strips a successor from both sides: `0 = 1`."
  hint (hidden := true) "Try `have h' : 0 = 1 := Nat.succ.inj h`."
  have h' : 0 = 1 := Nat.succ.inj h
  hint "`h'` makes `0` a successor. Which axiom does that break?"
  hint (hidden := true) "Use `Nat.succ_ne_zero 0` with `h'.symm`."
  hint (hidden := true) "Try `exact Nat.succ_ne_zero 0 h'.symm`."
  exact Nat.succ_ne_zero 0 h'.symm

/-!
# Conclusion

Any two different numerals differ the same way: peel off successors until one side is `0`. `decide` and `norm_num` do it for you, and later levels allow them.

# On paper

Recall $1 = 0 + 1$ and $2 = 1 + 1$. Suppose for contradiction that $1 = 2$. Then $0$ and $1$ have the same successor, so by injectivity of the successor function, $0 = 1 = 0 + 1$. Then $0$ is a successor, contradicting the axiom that $0$ is not a successor. Hence $1 \ne 2$.
-/
