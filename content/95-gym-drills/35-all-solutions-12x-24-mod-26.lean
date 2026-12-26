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
id: gym-drills.all-solutions-12x-24-mod-26
title: All solutions of 12x = 24 modulo 26
difficulty: 2
tags: congruences number-theory
needs: modular
---
-/

/-- For every natural number $x$: $12x \equiv 24 \pmod{26}$ if and only if $x \equiv 2 \pmod{13}$. -/
theorem drill_all_solutions_12x_24_mod_26 (x : ℕ) : 12 * x ≡ 24 [MOD 26] ↔ x ≡ 2 [MOD 13] := by
  hint (hidden := true) "$\\gcd(12, 26) = 2$ divides 24: divide the congruence through by 2 and solve modulo 13."
  hint (hidden := true) "Both sides are statements about remainders by constants, which `omega` decides."
  hint (hidden := true) "Try `unfold Nat.ModEq`."
  unfold Nat.ModEq
  omega

/-!
# On paper
$12x \equiv 24 \pmod{26}$ means $26 \mid 12x - 24$, i.e. $2 \cdot 13 \mid 2(6x - 12)$, i.e. $13 \mid 6x - 12$: so it is equivalent to $6x \equiv 12 \pmod{13}$. As $\gcd(6, 13) = 1$ and $6 \cdot 11 \equiv 1 \pmod{13}$, multiplying by $11$ (and back by $6$) shows this is equivalent to $x \equiv 11 \cdot 12 \equiv 2 \pmod{13}$.
-/
