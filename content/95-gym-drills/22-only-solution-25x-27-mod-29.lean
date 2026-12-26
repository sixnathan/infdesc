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
id: gym-drills.only-solution-25x-27-mod-29
title: The only solution of 25x = 27 modulo 29
difficulty: 2
tags: congruences number-theory
needs: modular
goal_form: intro h
---
-/

/-- If $25x \equiv 27 \pmod{29}$ then $x \equiv 15 \pmod{29}$. -/
theorem drill_only_solution_25x_27_mod_29 (x : ℕ) :
    25 * x ≡ 27 [MOD 29] → x ≡ 15 [MOD 29] := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Multiply the hypothesis by an inverse of 25 modulo 29."
  hint (hidden := true) "A congruence is an equation of remainders; `omega` handles remainders by constants."
  hint (hidden := true) "Try `unfold Nat.ModEq at *`."
  unfold Nat.ModEq at *
  omega

/-!
# On paper
Since $25 \cdot 7 = 175 \equiv 1 \pmod{29}$, $7$ is an inverse of $25$ modulo $29$. Multiplying $25x \equiv 27$ by $7$ gives $x \equiv 175x \equiv 7 \cdot 27 = 189 \equiv 15 \pmod{29}$, using $175 \equiv 1$.
-/
