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
id: modular.cancel
title: Cancelling with an inverse
disabled_tactics: simp
---

# Intro

Cancelling is not always allowed in modular arithmetic: `2 * 1 ≡ 2 * 4 (mod 6)` but
`1 ≢ 4`. It is allowed when the factor has an inverse.
-/

/-- If $ua \equiv 1$ and $ax \equiv ay \pmod n$, then $x \equiv y \pmod n$. -/
theorem modular_cancel (n a x y u : ℤ) (hu : u * a ≡ 1 [ZMOD n]) (h : a * x ≡ a * y [ZMOD n]) :
    x ≡ y [ZMOD n] := by
  hint "The inverse `u` undoes the factor `a`. Use it to get from `a * x` back to `x`."
  hint (hidden := true) "Multiply both sides of `h` by `u`, in a `calc` chain from `x` to `y` that
  mixes `=` and `≡`:
  `x = 1 * x ≡ (u * a) * x = u * (a * x) ≡ u * (a * y) = (u * a) * y ≡ 1 * y = y`.
  The `≡` steps are `hu.symm.mul_right x`, `h.mul_left u` and `hu.mul_right y`."
  hint (hidden := true) "```
calc x = 1 * x := by ring
  _ ≡ u * a * x [ZMOD n] := hu.symm.mul_right x
  _ = u * (a * x) := by ring
  _ ≡ u * (a * y) [ZMOD n] := h.mul_left u
  _ = u * a * y := by ring
  _ ≡ 1 * y [ZMOD n] := hu.mul_right y
  _ = y := by ring
```"
  calc x = 1 * x := by ring
    _ ≡ u * a * x [ZMOD n] := hu.symm.mul_right x
    _ = u * (a * x) := by ring
    _ ≡ u * (a * y) [ZMOD n] := h.mul_left u
    _ = u * a * y := by ring
    _ ≡ 1 * y [ZMOD n] := hu.mul_right y
    _ = y := by ring

/-!
# Conclusion

Modulo a prime `p`, you can cancel any factor not divisible by `p`. Modular arithmetic modulo
a prime behaves very much like arithmetic with fractions.
-/
