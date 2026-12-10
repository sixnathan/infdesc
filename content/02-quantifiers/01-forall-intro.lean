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
id: quantifiers.forall-intro
title: For all
new_definitions: Forall
disabled_tactics: tauto
---

# Intro

**Strategy (proving a universal statement).** To prove `∀ x, P x`, let `x` be arbitrary and
prove `P x`. Since you assumed nothing about `x`, the argument works for every `x`.

In Lean this is `intro x`, the same tactic you use for implications.

**Strategy (assuming a universal statement).** If `h : ∀ x, P x`, then `P a` holds for any
particular `a` you like, and Lean writes the proof of it as `h a`.

Type `∀` as `\forall` or `\all`.
-/

variable (α : Type) (P Q : α → Prop)

/-- If every $x$ satisfies both $P(x)$ and $Q(x)$, then every $x$ satisfies $Q(x)$. -/
theorem quantifiers_forall_intro (h : ∀ x, P x ∧ Q x) : ∀ x, Q x := by
  hint "The goal starts with `∀`. How do you prove a statement about every `x`?"
  hint (hidden := true) "Start with an arbitrary `x`."
  hint (hidden := true) "Try `intro x`."
  intro x
  hint "What does `h` tell you about this particular `x`?"
  hint (hidden := true) "`h x` is a proof of `P x ∧ Q x`. Take it apart."
  hint (hidden := true) "Try `obtain ⟨hp, hq⟩ := h x`."
  obtain ⟨hp, hq⟩ := h x
  hint "Does one of your hypotheses say exactly what the goal says?"
  hint (hidden := true) "Try `exact hq`."
  exact hq

/-!
# Conclusion

The name after `intro` is your choice. It is a *bound* variable in the statement: `∀ x, Q x`
and `∀ y, Q y` say exactly the same thing.
-/
