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
id: modular.modeq-equivalence
title: An equivalence relation
new_theorems: Int.ModEq.refl Int.ModEq.symm Int.ModEq.trans
disabled_theorems: Int.ModEq.refl Int.ModEq.symm Int.ModEq.trans
---

# Intro

Congruence modulo `n` is an **equivalence relation**: reflexive, symmetric and transitive.

Lean's definition helps here: `a ≡ b [ZMOD n]` *means* `a % n = b % n`, and
`unfold Int.ModEq` shows it.

`Equivalence r` is a structure with three fields, one for each property. In the symmetry and
transitivity fields the variables are *implicit* (written in braces `{x y}`); `intro`
introduces them all the same.
-/

/-- Congruence modulo $n$ is an equivalence relation on $\mathbb{Z}$. -/
theorem modular_modeq_equivalence (n : ℤ) : Equivalence (fun a b : ℤ => a ≡ b [ZMOD n]) := by
  hint "An `Equivalence` has three fields. Split the goal into them."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Reflexivity. Introduce `x` and look at what the goal means by definition."
    hint (hidden := true) "`intro x`, then `unfold Int.ModEq`."
    intro x
    unfold Int.ModEq
    hint "Both sides are the same."
    hint (hidden := true) "Try `rfl`."
    rfl
  · hint "Symmetry. Introduce the variables and the hypothesis, then unfold the definition
    everywhere."
    hint (hidden := true) "`intro x y h`, then `unfold Int.ModEq at *`."
    intro x y h
    unfold Int.ModEq at *
    hint "Now `h` is an equation between remainders, and the goal is the same equation flipped."
    hint (hidden := true) "Try `exact h.symm`."
    exact h.symm
  · hint "Transitivity: start as for symmetry, with two hypotheses."
    hint (hidden := true) "`intro x y z h1 h2`, then `unfold Int.ModEq at *`."
    intro x y z h1 h2
    unfold Int.ModEq at *
    hint "Chain the two equations."
    hint (hidden := true) "Try `exact h1.trans h2`."
    exact h1.trans h2

/-!
# Conclusion

The equivalence classes are the **congruence classes** `[a] = {a, a ± n, a ± 2n, …}`, and
there are exactly `n` of them for `n > 0`. They will reappear as the elements of `ZMod n`.

In your inventory: `Int.ModEq.refl a`, `h.symm`, `h1.trans h2`. Because they are registered
as transitivity facts, you can also chain congruences in a `calc` block.
-/
