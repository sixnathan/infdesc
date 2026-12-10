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
id: equivalence.iff-intro
title: If and only if
new_definitions: Iff
disabled_tactics: tauto
blocked_theorems: and_comm And.comm
---

# Intro

`p ↔ q` means `(p → q) ∧ (q → p)`: `p` implies `q`, and `q` implies `p`.

**Strategy (proving a biconditional).** Prove both directions separately.

In Lean, `constructor` splits a goal `p ↔ q` into the two goals `p → q` and `q → p`.
Type `↔` as `\iff`.
-/

variable (p q : Prop)

/-- $p \wedge q$ is logically equivalent to $q \wedge p$. -/
theorem equivalence_iff_intro : p ∧ q ↔ q ∧ p := by
  hint "How do you prove a biconditional?"
  hint (hidden := true) "Split the equivalence into its two directions."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "This direction is an implication whose hypothesis is an `∧`."
    hint (hidden := true) "Assume `p ∧ q` and take it apart at once."
    hint (hidden := true) "Try `rintro ⟨hp, hq⟩`."
    rintro ⟨hp, hq⟩
    hint "The goal is an `∧`. How do you prove one?"
    hint (hidden := true) "Try `constructor`, then `exact` each part."
    constructor
    · exact hq
    · exact hp
  · hint "This direction mirrors the first one."
    hint (hidden := true) "Try `rintro ⟨hq, hp⟩`, then `constructor`."
    rintro ⟨hq, hp⟩
    constructor
    · exact hp
    · exact hq

/-!
# Conclusion

The two directions are often called (⇒) and (⇐), or "only if" and "if".
-/
