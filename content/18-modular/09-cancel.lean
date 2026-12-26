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
goal_form: intro hu h
---

# Intro

Cancelling is not always allowed modulo `n`: `2 * 1 ≡ 2 * 4 (mod 6)`, but `1 ≢ 4`. It is
allowed when the factor has an inverse.
-/

/-- If $ua \equiv 1$ and $ax \equiv ay \pmod n$, then $x \equiv y \pmod n$. -/
theorem modular_cancel (n a x y u : ℤ) :
    u * a ≡ 1 [ZMOD n] → a * x ≡ a * y [ZMOD n] → x ≡ y [ZMOD n] := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hu h`."
  intro hu h
  hint "Use the inverse `u` to get from `a * x` back to `x`."
  hint (hidden := true) "A `calc` from `x` to `y`, via `hu.symm.mul_right x`, `h.mul_left u`, `hu.mul_right y`."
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

Modulo a prime `p`, any factor not divisible by `p` cancels. Arithmetic modulo a prime behaves
much like arithmetic with fractions.

# On paper

All congruences are modulo $n$. A congruence may be multiplied by any fixed integer, so
$$x = 1 \cdot x \equiv (ua)x = u(ax) \equiv u(ay) = (ua)y \equiv 1 \cdot y = y,$$
where the first and last steps use $ua \equiv 1$ and the middle step uses $ax \equiv ay$. Hence
$x \equiv y$ (mod $n$).
-/
