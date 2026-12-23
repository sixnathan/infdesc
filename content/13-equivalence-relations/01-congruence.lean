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
id: equivalence-relations.congruence
title: Congruence mod n
new_definitions: Int.ModEq
new_theorems: Int.modEq_iff_dvd
disabled_tactics: decide omega rfl simp tauto constructor
---

# Intro

**Definition.** Let $n$ be an integer. Integers $a$ and $b$ are *congruent modulo $n$*, written
$a \equiv b \pmod{n}$, if $n \mid b - a$: they differ by a multiple of $n$. On a clock with $n$
hours they land on the same hour. For example $17 \equiv 2 \pmod{5}$, since $5 \mid -15$, and
$17 \not\equiv 3 \pmod{5}$.

Lean writes `a ≡ b [ZMOD n]` and defines it by remainders. Rewriting with `Int.modEq_iff_dvd` turns
it into `n ∣ b - a`: `rw` rewrites with an `↔` as it does with an `=`.

Type `\equiv` for ≡.
-/

/-- $7 \equiv 1 \pmod 3$. -/
theorem eqrel_congruence : (7 : ℤ) ≡ 1 [ZMOD 3] := by
  hint "Turn the congruence into a divisibility statement."
  hint (hidden := true) "Rewrite with `Int.modEq_iff_dvd`."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd]`."
  rw [Int.modEq_iff_dvd]
  hint "Which `k` gives `1 - 7 = 3 * k`?"
  hint (hidden := true) "Try `use -2`."
  use -2
  hint "Check the arithmetic."
  hint (hidden := true) "`norm_num`, from the Numbers world, does arithmetic. Try `norm_num`."
  norm_num

/-!
# On paper
By definition, $7 \equiv 1$ (mod $3$) means $3 \mid 1 - 7$, that is, $1 - 7 = 3k$ for some integer $k$. Take $k = -2$: indeed $3 \cdot (-2) = -6 = 1 - 7$.
-/
