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
id: gym-drills.only-solution-21x-4-mod-31
title: The only solution of 21x = 4 modulo 31
difficulty: 2
tags: number-theory congruences
---
-/

/-- If $21x \equiv 4 \pmod{31}$ then $x \equiv 12 \pmod{31}$. -/
theorem drill_only_solution_21x_4_mod_31 (x : ℕ) (h : 21 * x ≡ 4 [MOD 31]) : x ≡ 12 [MOD 31] := by
  hint (hidden := true) "Multiply the hypothesis by an inverse of 21 modulo 31."
  hint (hidden := true) "A congruence is an equation of remainders; `omega` handles remainders by constants."
  hint (hidden := true) "Try `unfold Nat.ModEq at *`."
  unfold Nat.ModEq at *
  omega

/-!
# On paper
Since $21 \cdot 3 = 63 \equiv 1 \pmod{31}$, $3$ is an inverse of $21$ modulo $31$. Multiplying $21x \equiv 4$ by $3$ gives $x \equiv 63x \equiv 3 \cdot 4 = 12 \equiv 12 \pmod{31}$, using $63 \equiv 1$.
-/
