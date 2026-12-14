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
id: division.boss-diophantine
title: "Boss: solving a x + b y = c"
new_theorems: Int.natCast_dvd_natCast
blocked_theorems: Int.gcd_dvd_iff
---

# Intro

**Theorem.** `a * x + b * y = c` has an integer solution if and only if `gcd(a, b) ∣ c`.

One new fact moves divisibility between ℕ and ℤ:

```
Int.natCast_dvd_natCast : (↑m ∣ ↑n) ↔ m ∣ n
```
-/

/-- For natural numbers $a, b$ and an integer $c$, $ax + by = c$ has an integer solution iff $\gcd(a, b) \mid c$. -/
theorem division_boss_diophantine (a b : ℕ) (c : ℤ) :
    (∃ x y : ℤ, a * x + b * y = c) ↔ (Nat.gcd a b : ℤ) ∣ c := by
  hint "An `↔` has two directions."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Start from a solution."
    hint (hidden := true) "Try `rintro ⟨x, y, rfl⟩`."
    rintro ⟨x, y, rfl⟩
    hint "The gcd divides `a` and `b`. But the goal lives in ℤ."
    hint (hidden := true) "Move `Nat.gcd a b ∣ a` to ℤ with `Int.natCast_dvd_natCast`."
    hint (hidden := true) "Try `have ha : (Nat.gcd a b : ℤ) ∣ a := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)`, and `hb` likewise."
    have ha : (Nat.gcd a b : ℤ) ∣ a := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
    have hb : (Nat.gcd a b : ℤ) ∣ b := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
    hint "Combine `ha` and `hb` as in the linear combinations level."
    hint (hidden := true) "Try `exact dvd_add (ha.mul_right x) (hb.mul_right y)`."
    exact dvd_add (ha.mul_right x) (hb.mul_right y)
  · hint "Start by unpacking the divisibility."
    hint (hidden := true) "Try `rintro ⟨k, rfl⟩`."
    rintro ⟨k, rfl⟩
    hint "Which theorem writes the gcd as a combination of `a` and `b`?"
    hint (hidden := true) "Bézout's coefficients `Nat.gcdA a b`, `Nat.gcdB a b`, scaled by `k`."
    hint (hidden := true) "Try `use Nat.gcdA a b * k, Nat.gcdB a b * k`, then `rw [Nat.gcd_eq_gcd_ab]` and `ring`."
    use Nat.gcdA a b * k, Nat.gcdB a b * k
    rw [Nat.gcd_eq_gcd_ab]
    ring

/-!
# Conclusion

For instance `6 * x + 9 * y = c` is solvable exactly when `3 ∣ c`.

# On paper

Let $d = \gcd(a, b)$.

Suppose first that $ax + by = c$ for some integers $x, y$. Since $d \mid a$ and $d \mid b$, $d$
divides the combination $ax + by = c$.

Conversely, suppose $d \mid c$, say $c = dk$. By Bézout's lemma there are integers $s, t$ with
$d = as + bt$. Multiplying by $k$ gives $c = a(sk) + b(tk)$, so $x = sk$, $y = tk$ is a solution.
-/
