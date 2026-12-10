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
id: modular.totient
title: Euler's totient function
new_definitions: Nat.totient
new_theorems: Nat.totient_eq_card_coprime Finset.card_erase_of_mem
blocked_theorems: Nat.totient_prime Nat.totient_eq_iff_prime ZMod.card_units
---

# Intro

Fermat's little theorem fails for composite moduli, so what replaces the exponent `p - 1`?
The **totient** of `n`, written `φ(n)` (type `φ` as `\phi`, or write `Nat.totient n`), is the
number of `k` with `0 ≤ k < n` that are coprime to `n`. Lean's definition unfolds to

`Nat.totient_eq_card_coprime n : φ n = {a ∈ Finset.range n | n.Coprime a}.card`,

the size of a finite set. For example `φ(6) = 2` (only `1` and `5`), and `φ(1) = 1`. This level
computes `φ(p)` for a prime `p`.

New: removing an element from a finite set lowers its size by one,

`Finset.card_erase_of_mem : a ∈ s → (s.erase a).card = s.card - 1`;

recall `Finset.card_range n : (Finset.range n).card = n` from the Finite Sets world.

To compare two finite sets, `ext a` reduces to membership, and `simp` unfolds the membership
conditions (`a ∈ Finset.range p` becomes `a < p`).
-/

open scoped Nat

/-- If $p$ is prime, then $\varphi(p) = p - 1$. -/
theorem modular_totient (p : ℕ) (hp : Nat.Prime p) : φ p = p - 1 := by
  hint "Turn `φ p` into the size of a finite set."
  hint (hidden := true) "Try `rw [Nat.totient_eq_card_coprime]`."
  rw [Nat.totient_eq_card_coprime]
  hint "Which `a < p` are coprime to the prime `p`? Describe the set more simply."
  hint (hidden := true) "All of them except `0`: the set is `(Finset.range p).erase 0`, which has
  `p - 1` elements."
  hint (hidden := true) "State it: `have h : {a ∈ Finset.range p | p.Coprime a} = (Finset.range p).erase 0 := by`."
  have h : {a ∈ Finset.range p | p.Coprime a} = (Finset.range p).erase 0 := by
    hint "Compare the two sets element by element."
    hint (hidden := true) "`ext a`, then `simp` to unfold the memberships."
    ext a
    simp
    hint "Coprime to the prime `p` means not divisible by `p`."
    hint (hidden := true) "`rw [Nat.Prime.coprime_iff_not_dvd hp]`, then `constructor`."
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    constructor
    · hint "If `a = 0`, then `p ∣ a`."
      hint (hidden := true) "`rintro ⟨h1, h2⟩`, `refine ⟨?_, h1⟩`, `rintro rfl`, `exact h2 (dvd_zero p)`."
      rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rintro rfl
      exact h2 (dvd_zero p)
    · hint "A divisor `p` of `a` with `0 < a` satisfies `p ≤ a`: `Nat.le_of_dvd`."
      hint (hidden := true) "`rintro ⟨h1, h2⟩`, `refine ⟨h2, ?_⟩`, `intro h`,
      `have := Nat.le_of_dvd (by omega) h`, `omega`."
      rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
  hint "Now count the elements of `(Finset.range p).erase 0`."
  hint (hidden := true) "Try `rw [h, Finset.card_erase_of_mem, Finset.card_range]`."
  rw [h, Finset.card_erase_of_mem, Finset.card_range]
  hint "Left to show: `0 ∈ Finset.range p`. `simp` turns it into `0 < p`."
  hint (hidden := true) "`simp`, then `exact hp.pos`."
  simp
  exact hp.pos

/-!
# Conclusion

This is the book's Example 7.3.27: `φ(7) = 6`, `φ(13) = 12`. For composite numbers the
totient is smaller: `φ(6) = 2`, and the book computes `φ(100) = 40` from `100 = 2² × 5²`.
-/
