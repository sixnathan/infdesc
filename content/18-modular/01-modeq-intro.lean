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
id: modular.modeq-intro
title: Congruence
disabled_tactics: decide norm_num simp omega rfl tauto
---

# Intro

**Definition.** Let $n$ be an integer. Integers $a$ and $b$ are *congruent modulo $n$*, written
$a \equiv b \pmod{n}$, if $n \mid b - a$: they differ by a multiple of $n$. On a clock with $n$
hours they land on the same hour. For example $17 \equiv 2 \pmod{5}$, since $5 \mid -15$, and
$17 \not\equiv 3 \pmod{5}$.

Lean writes `a ≡ b [ZMOD n]` and defines it by equal remainders, `a % n = b % n`. This rewrite
gives the divisibility form:

```
Int.modEq_iff_dvd : a ≡ b [ZMOD n] ↔ n ∣ b - a
```

Type `\equiv` for ≡.
-/

/-- $38 \equiv 3 \pmod 7$. -/
theorem modular_modeq_intro : (38 : ℤ) ≡ 3 [ZMOD 7] := by
  hint "Work with the divisibility form of the congruence."
  hint (hidden := true) "Rewrite with `Int.modEq_iff_dvd`."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd]`."
  rw [Int.modEq_iff_dvd]
  hint "Which multiple of `7` is `3 - 38`?"
  hint (hidden := true) "`3 - 38 = -35 = 7 * (-5)`."
  hint (hidden := true) "Try `use -5`, then `ring`."
  use -5
  ring

/-!
# Conclusion

The book writes `38 ≡ 3 (mod 7)`. Lean's `[ZMOD n]` is for integers; `[MOD n]` is the version
for natural numbers.

# On paper

We have $38 - 3 = 35 = 7 \cdot 5$, so $7 \mid 38 - 3$, which means $38 \equiv 3$ (mod $7$).
-/
