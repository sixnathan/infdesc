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
id: division.coprime-succ
title: Neighbours are coprime
new_definitions: Nat.Coprime
new_theorems: Nat.dvd_one
disabled_tactics: decide omega simp norm_num
blocked_theorems: Nat.coprime_self_add_right Nat.coprime_add_self_right
---

# Intro

**Definition.** $a$ and $b$ are *coprime* if their only common positive divisor is $1$, that is
$\gcd(a, b) = 1$. For example $8$ and $15$ are coprime though neither is prime, and $6$ and $15$
are not: $3$ divides both. Lean writes `Nat.Coprime a b` for `Nat.gcd a b = 1`, and
`unfold Nat.Coprime` shows it. A new fact about `1`:

```
Nat.dvd_one : n ∣ 1 ↔ n = 1
```
-/

/-- For every $n$, $n$ and $n + 1$ are coprime. -/
theorem division_coprime_succ (n : ℕ) : Nat.Coprime n (n + 1) := by
  hint "What does `Nat.Coprime` mean?"
  hint (hidden := true) "Try `unfold Nat.Coprime`."
  unfold Nat.Coprime
  hint "Can you turn `_ = 1` into a divisibility goal?"
  hint (hidden := true) "Showing `Nat.gcd n (n + 1) ∣ 1` is enough."
  hint (hidden := true) "Try `apply Nat.dvd_one.mp`."
  apply Nat.dvd_one.mp
  hint "Anything dividing `n` and `n + 1` divides their difference."
  hint (hidden := true) "Cancel the `n` with `Nat.dvd_add_right`."
  hint (hidden := true) "Try `exact (Nat.dvd_add_right (Nat.gcd_dvd_left n (n + 1))).mp (Nat.gcd_dvd_right n (n + 1))`."
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left n (n + 1))).mp (Nat.gcd_dvd_right n (n + 1))

/-!
# Conclusion

The same argument shows that every common divisor of `a` and `b` divides `a - b`.

# On paper

Let $d = \gcd(n, n + 1)$. Then $d \mid n$ and $d \mid n + 1$, so $d$ divides the difference
$(n + 1) - n = 1$. The only natural number dividing $1$ is $1$, so $d = 1$, that is, $n$ and $n + 1$
are coprime.
-/
