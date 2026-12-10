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

Prove that `ℤ` and `ℕ` have the same cardinality.

Some tools for encoding:

- `z.toNat` is the integer `z` if `z ≥ 0`, and `0` otherwise.
- `Nat.pair a b : ℕ` encodes a pair of naturals as a single natural, and
  `Nat.pair_eq_pair : Nat.pair a b = Nat.pair c d ↔ a = c ∧ b = d` decodes it.

(`simp` knows that both cardinalities equal `ℵ₀`, so it is switched off here.)
-/

open Cardinal

/-- $|\mathbb{Z}| = |\mathbb{N}|$. -/
theorem cardinality_boss : #ℤ = #ℕ := by
  hint "Strategy: find an injection each way, then let Schröder–Bernstein do the rest."
  hint (hidden := true) "Start with the hard direction, an injection `ℤ → ℕ`. Encode an integer
    `z` by a pair of naturals: its positive part `z.toNat` and its negative part `(-z).toNat`.
    Then encode the pair with `Nat.pair`."
  hint (hidden := true) "`have hf : Function.Injective (fun z : ℤ => Nat.pair z.toNat (-z).toNat) := by`
    followed by its proof on indented lines."
  have hf : Function.Injective (fun z : ℤ => Nat.pair z.toNat (-z).toNat) := by
    hint (hidden := true) "`intro a b h`"
    intro a b h
    hint "Decode `{h}`: if the codes agree, what do you know?"
    hint (hidden := true) "`rw [Nat.pair_eq_pair] at {h}`"
    rw [Nat.pair_eq_pair] at h
    hint (hidden := true) "`h` now says the positive and negative parts agree: `omega`."
    omega
  hint "Now an injection `ℕ → ℤ`. You have seen one before."
  hint (hidden := true) "The inclusion, as in the injection level:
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
