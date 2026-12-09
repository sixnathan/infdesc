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
id: cardinality.boss
title: "Boss: ℤ and ℕ have the same size"
disabled_tactics: simp norm_num
blocked_theorems: Cardinal.mk_int Cardinal.mk_eq_aleph0 Cardinal.mk_denumerable
---

# Intro

Prove that `ℤ` and `ℕ` have the same cardinality, by finding an injection each way.

- `ℕ → ℤ`: the inclusion `n ↦ (n : ℤ)`, as in the injection level.
- `ℤ → ℕ`: encode an integer `z` by the pair of naturals `(z.toNat, (-z).toNat)` (its positive
  and negative parts), then encode the pair with `Nat.pair`. So use
  `z ↦ Nat.pair z.toNat (-z).toNat`. If two integers have the same code, `Nat.pair_eq_pair`
  says their parts agree, and `omega` finishes.

Then let Schröder–Bernstein do the rest, as in the previous levels.

(`simp` knows that both cardinalities equal `ℵ₀`, so it is switched off here.)
-/

open Cardinal

/-- $|\mathbb{Z}| = |\mathbb{N}|$. -/
theorem cardinality_boss : #ℤ = #ℕ := by
  hint "First record the injection `ℤ → ℕ`:
    `have hf : Function.Injective (fun z : ℤ => Nat.pair z.toNat (-z).toNat) := by`
    followed by its proof on indented lines."
  have hf : Function.Injective (fun z : ℤ => Nat.pair z.toNat (-z).toNat) := by
    intro a b h
    hint "Decode `h` with `rw [Nat.pair_eq_pair] at h`."
    rw [Nat.pair_eq_pair] at h
    hint (hidden := true) "`h` now says the positive and negative parts agree: `omega`."
    omega
  hint "Now the injection `ℕ → ℤ`:
    `have hg : Function.Injective (fun n : ℕ => (n : ℤ)) := by` and its proof."
  have hg : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro a b h
    hint (hidden := true) "`dsimp at h`, then `exact_mod_cast h`."
    dsimp at h
    exact_mod_cast h
  hint "Apply Schröder–Bernstein and turn the bijection into an equality of cardinals."
  hint (hidden := true) "`obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein hf hg`, then
    `exact Cardinal.mk_congr (Equiv.ofBijective h hh)`."
  obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein hf hg
  exact Cardinal.mk_congr (Equiv.ofBijective h hh)

/-!
# Conclusion

`ℤ` and `ℕ` are the same size, although `ℕ ⊊ ℤ`. Neither of the injections you used is a
bijection; Schröder–Bernstein supplied one for you. Next world: adding, multiplying and
exponentiating cardinals.
-/
