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
id: division.gcd-comm
title: Greatest common divisors
new_definitions: Nat.gcd
new_theorems: Nat.gcd_dvd_left Nat.gcd_dvd_right Nat.dvd_gcd Nat.gcd_comm
disabled_theorems: Nat.gcd_comm
---

# Intro

**Definition.** The *greatest common divisor* $\gcd(a, b)$ is the largest integer dividing both
$a$ and $b$. It has a stronger property: every common divisor divides it. For example
$\gcd(12, 18) = 6$, and the common divisors $1, 2, 3, 6$ all divide $6$. Lean's `Nat.gcd a b`
divides `a` (`Nat.gcd_dvd_left`) and `b` (`Nat.gcd_dvd_right`), and every common divisor divides it:

```
Nat.dvd_gcd : k ∣ a → k ∣ b → k ∣ Nat.gcd a b
```

> On ℕ, two numbers that divide each other are equal (`dvd_antisymm`).
-/

/-- $\gcd(a, b) = \gcd(b, a)$. -/
theorem division_gcd_comm (a b : ℕ) : Nat.gcd a b = Nat.gcd b a := by
  hint "The gcd facts speak of divisibility. How can that prove an equation?"
  hint (hidden := true) "Show each side divides the other."
  hint (hidden := true) "Try `apply dvd_antisymm`."
  apply dvd_antisymm
  · hint "Which fact concludes `k ∣ Nat.gcd b a`?"
    hint (hidden := true) "Show it divides both `b` and `a`."
    hint (hidden := true) "Try `apply Nat.dvd_gcd`, then `exact Nat.gcd_dvd_right a b` and `exact Nat.gcd_dvd_left a b`."
    apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_right a b
    · exact Nat.gcd_dvd_left a b
  · hint (hidden := true) "The same, with `a` and `b` swapped. Try `apply Nat.dvd_gcd`."
    apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_right b a
    · exact Nat.gcd_dvd_left b a

/-!
# Conclusion

"Each divides the other" proves most gcd identities. The library calls this one
`Nat.gcd_comm`.

# On paper

Let $d = \gcd(a, b)$ and $e = \gcd(b, a)$. Since $d$ divides both $b$ and $a$, it is a common
divisor of $b$ and $a$, so $d \mid e$ by the defining property of $e$. By the same argument with
the roles exchanged, $e \mid d$. Two natural numbers that divide each other are equal, so $d = e$.
-/
