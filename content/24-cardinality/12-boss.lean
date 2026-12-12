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

`z.toNat` is `z` when `z ≥ 0`, and `0` otherwise. `Nat.pair a b : ℕ` encodes two naturals as one,
and this decodes it:

```
Nat.pair_eq_pair : Nat.pair a b = Nat.pair c d ↔ a = c ∧ b = d
```

> `simp` knows both cardinalities are ℵ₀, so it is off here.
-/

open Cardinal

/-- $|\mathbb{Z}| = |\mathbb{N}|$. -/
theorem cardinality_boss : #ℤ = #ℕ := by
  hint "Find an injection each way, then apply Schröder–Bernstein."
  hint (hidden := true) "Encode `z` by `z.toNat` and `(-z).toNat`, then `Nat.pair`."
  hint (hidden := true) "Try `have hf : Function.Injective (fun z : ℤ => Nat.pair z.toNat (-z).toNat) := by`."
  have hf : Function.Injective (fun z : ℤ => Nat.pair z.toNat (-z).toNat) := by
    hint (hidden := true) "Try `intro a b h`."
    intro a b h
    hint "Decode `{h}`: if the codes agree, what do you know?"
    hint (hidden := true) "Try `rw [Nat.pair_eq_pair] at {h}`."
    rw [Nat.pair_eq_pair] at h
    hint (hidden := true) "Both parts agree. Try `omega`."
    omega
  hint "Now an injection `ℕ → ℤ`. You have seen one."
  hint (hidden := true) "Try `have hg : Function.Injective (fun n : ℕ => (n : ℤ)) := by`."
  have hg : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro a b h
    hint (hidden := true) "Try `dsimp at h`, then `exact_mod_cast h`."
    dsimp at h
    exact_mod_cast h
  hint "Apply Schröder–Bernstein, then turn the bijection into equal cardinals."
  hint (hidden := true) "Try `obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein hf hg`, then `exact Cardinal.mk_congr (Equiv.ofBijective h hh)`."
  obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein hf hg
  exact Cardinal.mk_congr (Equiv.ofBijective h hh)

/-!
# Conclusion

`ℤ` and `ℕ` have the same size although `ℕ ⊊ ℤ`, and neither injection you built is a bijection.
-/
