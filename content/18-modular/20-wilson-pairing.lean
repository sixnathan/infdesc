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
id: modular.wilson-pairing
title: Pairing off inverses
new_theorems: Finset.prod_involution Finset.mem_erase Finset.mem_univ mul_inv_cancel₀ inv_ne_zero inv_inv inv_neg inv_one
provides: true
blocked_theorems: FiniteField.prod_univ_units_id_eq_neg_one ZMod.wilsons_lemma ZMod.prod_Ico_one_prime mul_self_eq_one_iff mul_self_eq_mul_self_iff Units.inv_eq_self_iff
---

# Intro

Modulo a prime `p`, every nonzero class `x` has an inverse `x⁻¹` (`ZMod p` is a field). Take
the nonzero classes other than `-1`:

`(Finset.univ.erase 0).erase (-1)`

(`Finset.univ` is the set of all classes, `s.erase a` removes `a` from `s`, and
`Finset.mem_erase : a ∈ s.erase b ↔ a ≠ b ∧ a ∈ s`). Their product is `1`.

New: a product whose factors can be paired off is `1` when every pair multiplies to `1`:

`Finset.prod_involution g h1 h2 h3 h4 : ∏ x ∈ s, f x = 1`

for a pairing `g x hx` of `s` (`hx : x ∈ s`), given four facts:

1. `h1 : ∀ x hx, f x * f (g x hx) = 1`: pairs multiply to `1`;
2. `h2 : ∀ x hx, f x ≠ 1 → g x hx ≠ x`: only `1` may be its own partner;
3. `h3 : ∀ x hx, g x hx ∈ s`: partners stay in `s`;
4. `h4 : ∀ x hx, g (g x hx) _ = x`: the partner of the partner is `x`.

Field facts: `mul_inv_cancel₀ : a ≠ 0 → a * a⁻¹ = 1`, `inv_ne_zero : a ≠ 0 → a⁻¹ ≠ 0`,
`inv_inv a : a⁻¹⁻¹ = a`, `inv_neg : (-a)⁻¹ = -a⁻¹`, `inv_one : 1⁻¹ = 1`, and
`Finset.mem_univ a : a ∈ Finset.univ`.
-/

/-- If $p$ is prime, the product of the classes modulo $p$ other than $0$ and $-1$ is $1$. -/
theorem prod_pairing_eq_one (p : ℕ) [Fact (Nat.Prime p)] :
    ∏ x ∈ (Finset.univ.erase (0 : ZMod p)).erase (-1), x = 1 := by
  hint "Pair the classes off so that each pair multiplies to `1`. Who is the partner of `x`?"
  hint (hidden := true) "Pair `x` with `x⁻¹` using `Finset.prod_involution`. Only `x = 1` and
  `x = -1` are their own inverse (previous level), and `-1` was removed."
  hint (hidden := true) "Try `refine Finset.prod_involution (fun x _ => x⁻¹) ?_ ?_ ?_ ?_`."
  refine Finset.prod_involution (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
  · hint "Pairs multiply to `1`. Introduce `x` and its membership, and unpack the membership."
    hint (hidden := true) "`intro x hx`, then `rw [Finset.mem_erase, Finset.mem_erase] at hx`."
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    hint "`hx : x ≠ -1 ∧ x ≠ 0 ∧ x ∈ Finset.univ`, and `mul_inv_cancel₀` needs `x ≠ 0`."
    hint (hidden := true) "`exact mul_inv_cancel₀ hx.2.1`."
    exact mul_inv_cancel₀ hx.2.1
  · hint "Nobody but `1` is their own partner. Introduce everything and unpack the membership."
    hint (hidden := true) "`intro x hx h1 h2`, then `rw [Finset.mem_erase, Finset.mem_erase] at hx`."
    intro x hx h1 h2
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    hint "From `h2 : x⁻¹ = x`, get `x * x = 1`."
    hint (hidden := true) "```
have h3 : x * x = 1 := by
  calc x * x = x * x⁻¹ := by rw [h2]
    _ = 1 := mul_inv_cancel₀ hx.2.1
```"
    have h3 : x * x = 1 := by
      calc x * x = x * x⁻¹ := by rw [h2]
        _ = 1 := mul_inv_cancel₀ hx.2.1
    hint "Now `x * x = 1`: use the previous level."
    hint (hidden := true) "Try `rcases self_inverse_mod_prime p x h3 with h4 | h4`."
    rcases self_inverse_mod_prime p x h3 with h4 | h4
    · exact h1 h4
    · exact hx.1 h4
  · hint "Partners stay in the set. Introduce `x` and unpack all the memberships."
    hint (hidden := true) "`intro x hx`, then `rw [Finset.mem_erase, Finset.mem_erase] at *`."
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase] at *
    hint "Three things to show: `x⁻¹ ≠ -1`, `x⁻¹ ≠ 0`, `x⁻¹ ∈ Finset.univ`. The last two are quick."
    hint (hidden := true) "They are `inv_ne_zero hx.2.1` and `Finset.mem_univ _`:
    `refine ⟨?_, inv_ne_zero hx.2.1, Finset.mem_univ _⟩`."
    refine ⟨?_, inv_ne_zero hx.2.1, Finset.mem_univ _⟩
    hint "If `x⁻¹ = -1`, then `x = (x⁻¹)⁻¹ = (-1)⁻¹ = -1`, but `x ≠ -1`."
    hint (hidden := true) "`intro h`, `apply hx.1`, `rw [← inv_inv x, h, inv_neg, inv_one]`."
    intro h
    apply hx.1
    rw [← inv_inv x, h, inv_neg, inv_one]
  · hint "The partner of the partner is `x⁻¹⁻¹`."
    hint (hidden := true) "`intro x hx`, then `exact inv_inv x`."
    intro x hx
    exact inv_inv x

/-!
# Conclusion

Now in your inventory as `prod_pairing_eq_one`. Modulo `7`: `2 * 4 = 8 ≡ 1` and
`3 * 5 = 15 ≡ 1`, so `1 * 2 * 3 * 4 * 5 ≡ 1`.
-/
