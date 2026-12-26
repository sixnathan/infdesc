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
id: modular.inverse
title: Inverses modulo n
disabled_tactics: simp
goal_form: intro h
---

# Intro

**Definition.** `u` is an *inverse of `a` modulo `n`* if `a * u ≡ 1 [ZMOD n]`. For example `5`
is an inverse of `3` modulo `7`, as `15 = 2 * 7 + 1`.

An inverse exists exactly when `a` and `n` are coprime. This level proves one direction, via
Bézout.
-/

/-- If $ua + vn = 1$ then $u$ is an inverse of $a$ modulo $n$. -/
theorem modular_inverse (a n u v : ℤ) :
    u * a + v * n = 1 → a * u ≡ 1 [ZMOD n] := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Use the divisibility form."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd]`."
  rw [Int.modEq_iff_dvd]
  hint "You need `n ∣ 1 - a * u`. Rearrange `h`."
  hint (hidden := true) "By `h`, `1 - a * u = v * n`."
  hint (hidden := true) "Try `use v`, then `linarith`."
  use v
  linarith

/-!
# Conclusion

With Bézout's lemma: if `gcd(a, n) = 1`, then `a` has an inverse modulo `n`. Modulo a prime
`p`, every `a` with `p ∤ a` has one.

# On paper

From $ua + vn = 1$ we get $au - 1 = -vn = n(-v)$. So $n \mid au - 1$, that is,
$au \equiv 1$ (mod $n$).
-/
