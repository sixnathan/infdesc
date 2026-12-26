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
id: gym-number-theory.crt-small
title: "Two congruences"
difficulty: 1
tags: modular
needs: modular
---
-/

/-- For an integer $x$: $x \equiv 2 \pmod 3$ and $x \equiv 3 \pmod 5$ if and only if $x \equiv 8 \pmod{15}$. -/
theorem gym_nt_crt_small (x : ℤ) : (x ≡ 2 [ZMOD 3] ∧ x ≡ 3 [ZMOD 5]) ↔ x ≡ 8 [ZMOD 15] := by
  hint (hidden := true) "$8$ satisfies both congruences, and an integer is divisible by $3$ and by $5$ exactly when it is divisible by $15$."
  hint (hidden := true) "`Int.ModEq` unfolds to equal remainders, which `omega` understands."
  hint (hidden := true) "Try `simp only [Int.ModEq]`, then `omega`."
  simp only [Int.ModEq]
  omega

/-!
# On paper
$8 = 2 \cdot 3 + 2 = 5 + 3$, so $8$ satisfies both congruences. Hence $x$ satisfies both iff $3 \mid x - 8$
and $5 \mid x - 8$. Since $\gcd(3, 5) = 1$, this holds iff $15 \mid x - 8$: if $x - 8 = 3m$ and $5 \mid 3m$
then $5 \mid m$ by Euclid's lemma. That is $x \equiv 8 \pmod{15}$.
-/
