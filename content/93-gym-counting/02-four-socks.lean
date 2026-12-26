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
id: gym-counting.four-socks
title: Four socks, three colours
difficulty: 1
tags: pigeonhole
needs: finite-sets
---
-/

/-- Any colouring $f : [4] \to [3]$ gives two different elements the same colour. -/
theorem gym_four_socks (f : Fin 4 → Fin 3) : ∃ i j, i ≠ j ∧ f i = f j := by
  hint (hidden := true) "Pigeonhole: there are more elements than colours."
  hint (hidden := true) "`Fintype.exists_ne_map_eq_of_card_lt f h` needs `h : Fintype.card (Fin 3) < Fintype.card (Fin 4)`."
  hint (hidden := true) "Try `have h : Fintype.card (Fin 3) < Fintype.card (Fin 4) := by ...`."
  have h : Fintype.card (Fin 3) < Fintype.card (Fin 4) := by
    rw [Fintype.card_fin, Fintype.card_fin]
    norm_num
  exact Fintype.exists_ne_map_eq_of_card_lt f h

/-!
# On paper
Suppose the four values $f(0), f(1), f(2), f(3)$ were pairwise distinct. Then $f$ would be an
injection from a 4-element set into a 3-element set, so its image would be a 4-element subset of
a 3-element set, which is impossible. Hence two distinct inputs $i \ne j$ have $f(i) = f(j)$.
-/
