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
id: cardinality.antisymm
title: Injections both ways
---

# Intro

In the language of cardinals, Cantor–Schröder–Bernstein says: if `#α ≤ #β` and `#β ≤ #α`, then
`#α = #β`. In other words, `≤` on cardinals is *antisymmetric*.

Let us prove it from injections. Schröder–Bernstein hands you a bijection `h`, and a bijection
gives equal cardinalities, as in the second level of this world.

Strategy: unpack the existence statement with `obtain ⟨h, hh⟩ := ...`, then turn `h` into an
`Equiv` with `Equiv.ofBijective`.
-/

open Cardinal

/-- Injections in both directions give equal cardinalities. -/
theorem cardinality_antisymm {α β : Type} (f : α → β) (g : β → α) (hf : Function.Injective f)
    (hg : Function.Injective g) : #α = #β := by
  hint "Get the bijection: `obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein hf hg`."
  obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein hf hg
  hint (hidden := true) "`exact Cardinal.mk_congr (Equiv.ofBijective h hh)`."
  exact Cardinal.mk_congr (Equiv.ofBijective h hh)

/-!
# Conclusion

To show two sets have the same cardinality, you now have two strategies: find a bijection, or find
an injection each way. (Mathlib also knows `≤` on cardinals is antisymmetric, as for any partial
order; its proof is exactly this argument.)
-/
