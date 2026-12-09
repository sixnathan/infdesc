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
id: equivalence.iff-elim
title: Using an equivalence
new_theorems: Iff.mp Iff.mpr
disabled_tactics: tauto
---

# Intro

If `h : p ↔ q`, then its two directions are

- `h.mp : p → q` (read "modus ponens", the forward direction), and
- `h.mpr : q → p` (the reverse direction).

So `h.mp hp : q` whenever `hp : p`. You can also take `h` apart with
`obtain ⟨hpq, hqp⟩ := h`, just like an "and".
-/

variable (p q : Prop)

/-- If $p \Leftrightarrow q$ and $\neg q$, then $\neg p$. -/
theorem equivalence_iff_elim (h : p ↔ q) (hnq : ¬q) : ¬p := by
  hint "The goal is a negation, so assume `p`."
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "Turn `hp : p` into a proof of `q` using the forward direction of `h`."
  hint (hidden := true) "Try `exact hnq (h.mp hp)`."
  exact hnq (h.mp hp)

/-!
# Conclusion

The names `mp` and `mpr` are a little cryptic, but you will see them everywhere.
-/
