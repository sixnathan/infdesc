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

Lean's definition makes this easy. `a ≡ b [ZMOD n]` *means* `a % n = b % n`
(`unfold Int.ModEq` shows it), and equality of remainders is obviously an equivalence.

`Equivalence r` is a structure with three fields, so `constructor` gives three goals. In the
symmetry and transitivity goals the variables are *implicit* (written in braces `{x y}`);
`intro` still introduces them, so start with `intro x y h`.
-/

/-- Congruence modulo $n$ is an equivalence relation on $\mathbb{Z}$. -/
theorem modular_modeq_equivalence (n : ℤ) : Equivalence (fun a b : ℤ => a ≡ b [ZMOD n]) := by
  hint "Split into the three properties: `constructor`."
  constructor
  · hint "Reflexivity. `intro x`, then `unfold Int.ModEq`; the goal `x % n = x % n` is `rfl`."
    intro x
    unfold Int.ModEq
    rfl
  · hint "Symmetry. `intro x y h`, unfold the definition everywhere with `unfold Int.ModEq at *`,
    and flip the equation with `h.symm`."
    intro x y h
    unfold Int.ModEq at *
    exact h.symm
  · hint "Transitivity: chain the two equations with `h1.trans h2`."
    hint (hidden := true) "`intro x y z h1 h2`, `unfold Int.ModEq at *`, `exact h1.trans h2`."
    intro x y z h1 h2
    unfold Int.ModEq at *
    exact h1.trans h2

/-!
# Conclusion

The equivalence classes are the **congruence classes** `[a] = {a, a ± n, a ± 2n, …}`, and
there are exactly `n` of them for `n > 0`. They will reappear as the elements of `ZMod n`.

In your inventory: `Int.ModEq.refl a`, `h.symm`, `h1.trans h2`. Because they are registered
as transitivity facts, you can also chain congruences in a `calc` block.
-/
