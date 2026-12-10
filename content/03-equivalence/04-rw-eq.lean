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
id: equivalence.rw-eq
title: Rewriting with equations
disabled_tactics: tauto
---

# Intro

`rw` also works with equations. If `h : s = t`, then `rw [h]` replaces every `s` in the goal by
`t`. It always rewrites from left to right.

To rewrite from right to left (replace `t` by `s`), write `rw [← h]`. Type `←` as `\l`.

You can do several rewrites in a row: `rw [h1, h2]` is `rw [h1]` followed by `rw [h2]`.
-/

variable (α : Type) (P : α → Prop)

/-- If $a = b$, $c = b$ and $P(a)$, then $P(c)$. -/
theorem equivalence_rw_eq (a b c : α) (hab : a = b) (hcb : c = b) (ha : P a) : P c := by
  hint "You know `P a` and want `P c`. Which equations connect `c` to `a`?"
  hint (hidden := true) "Rewrite `c` into `b`, and then `b` back into `a`. The second rewrite goes from right to left."
  hint (hidden := true) "Try `rw [hcb, ← hab]`."
  rw [hcb, ← hab]
  hint "Is the goal now one of your hypotheses?"
  hint (hidden := true) "Try `exact ha`."
  exact ha

/-!
# Conclusion

You could also have rewritten the hypothesis instead: `rw [hab, ← hcb] at ha` turns `ha`
into `P c`.
-/
