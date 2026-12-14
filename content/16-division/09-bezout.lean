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
id: division.bezout
title: Bézout's lemma
new_theorems: Nat.gcd_eq_gcd_ab Nat.gcd_zero_left Nat.eq_zero_or_pos Nat.cast_add Nat.cast_mul
disabled_theorems: Nat.gcd_eq_gcd_ab
blocked_theorems: Int.gcd_eq_gcd_ab Int.gcd_dvd_iff Nat.xgcd_val
---

# Intro

**Bézout's lemma.** For natural numbers `a`, `b` there are *integers* `x`, `y` with
`gcd(a, b) = a * x + b * y`.

Strong induction assumes the statement for every smaller number. `generalizing` keeps another
variable arbitrary in the induction hypothesis:

```
induction n using Nat.strong_induction_on generalizing m with
| _ n hn => …
```

> `↑a` is `a` seen as an integer. `Nat.cast_add` and `Nat.cast_mul` move `↑` through `+` and `*`.
-/

/-- Bézout: $\gcd(a, b) = ax + by$ for some integers $x$, $y$. -/
theorem division_bezout (a b : ℕ) : ∃ x y : ℤ, (Nat.gcd a b : ℤ) = a * x + b * y := by
  hint "Run the algorithm backwards. Solve the smaller pair `(b % a, a)` first."
  hint (hidden := true) "Strong induction on `a`, keeping `b` general."
  hint (hidden := true) "Try `induction a using Nat.strong_induction_on generalizing b with | _ a ih => …`."
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    hint "When does the Euclidean algorithm stop?"
    hint (hidden := true) "Split on whether `a` is `0` or positive."
    hint (hidden := true) "Try `rcases Nat.eq_zero_or_pos a with rfl | ha`."
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · hint "What is `Nat.gcd 0 b`?"
      hint (hidden := true) "It is `b`, so take `x = 0`, `y = 1`."
      hint (hidden := true) "Try `use 0, 1`, then `rw [Nat.gcd_zero_left]` and `ring`."
      use 0, 1
      rw [Nat.gcd_zero_left]
      ring
    · hint "Which smaller number can `ih` be used on?"
      hint (hidden := true) "The remainder `b % a`, paired with `a`."
      hint (hidden := true) "Try `obtain ⟨x, y, h⟩ := ih (b % a) (Nat.mod_lt b ha) a`."
      obtain ⟨x, y, h⟩ := ih (b % a) (Nat.mod_lt b ha) a
      hint "`h` is about `b % a`, the goal about `b`. How are they related?"
      hint (hidden := true) "Write the division of `b` by `a` in ℤ."
      hint (hidden := true) "Try `have hb : ((a * (b / a) + b % a : ℕ) : ℤ) = b := by rw [Nat.div_add_mod]`, then `rw [Nat.cast_add, Nat.cast_mul] at hb`."
      have hb : ((a * (b / a) + b % a : ℕ) : ℤ) = b := by rw [Nat.div_add_mod]
      rw [Nat.cast_add, Nat.cast_mul] at hb
      hint "Substitute `b % a = b - a * q` and collect multiples of `a` and `b`."
      hint (hidden := true) "The coefficients are `y - q * x` and `x`."
      hint (hidden := true) "Try `use y - (b / a : ℕ) * x, x`, then `rw [Nat.gcd_rec, h, ← hb]` and `ring`."
      use y - (b / a : ℕ) * x, x
      rw [Nat.gcd_rec, h, ← hb]
      ring

/-!
# Conclusion

So a number divides both `a` and `b` exactly when it divides `gcd(a, b)`, and `gcd(a, b)`
is the smallest positive value of `a * x + b * y`.

# On paper

We prove, by strong induction on $a$, that for every $b$ there are integers $x, y$ with
$\gcd(a, b) = ax + by$.

If $a = 0$, then $\gcd(0, b) = b = a \cdot 0 + b \cdot 1$.

If $a > 0$, divide $b$ by $a$: $b = aq + r$ with $0 \le r < a$. Since $r < a$, the induction
hypothesis applied to the pair $r, a$ gives integers $x, y$ with $\gcd(r, a) = rx + ay$. By the
Euclidean step, $\gcd(a, b) = \gcd(r, a)$. Substituting $r = b - aq$,
$$\gcd(a, b) = (b - aq)x + ay = a(y - qx) + bx,$$
so $y - qx$ and $x$ are the required coefficients.
-/
