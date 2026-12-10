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
id: quantifiers.boss
title: "Boss: negating a universal"
disabled_tactics: tauto
blocked_theorems: Classical.exists_not_of_not_forall Classical.not_forall not_forall_not
---

# Intro

If it is not true that every `x` satisfies `P`, then some `x` fails to satisfy `P`.

This sounds obvious, but there is no witness in sight: you only know that `∀ x, P x` leads to a
contradiction.
-/

variable (α : Type) (P : α → Prop)

/-- If $\neg \forall x, P(x)$, then $\exists x, \neg P(x)$. -/
theorem quantifiers_boss (h : ¬ ∀ x, P x) : ∃ x, ¬ P x := by
  hint "There is no witness in sight. Which proof strategy does not need one?"
  hint (hidden := true) "Proof by contradiction: suppose there is no such `x`."
  hint (hidden := true) "Try `by_contra hne`."
  by_contra hne
  hint "The goal is `False`. Which hypothesis could produce it?"
  hint (hidden := true) "To contradict `h`, you need to prove `∀ x, P x`."
  hint (hidden := true) "Try `apply h`."
  apply h
  hint "The goal starts with `∀ x`."
  hint (hidden := true) "Try `intro x`."
  intro x
  hint "How can you prove `P x` when you know nothing about `x`?"
  hint (hidden := true) "By contradiction again."
  hint (hidden := true) "Try `by_contra hx`."
  by_contra hx
  hint "Which hypothesis does `hx : ¬ P x` let you contradict?"
  hint (hidden := true) "Now `x` would be exactly the object that `hne` says does not exist."
  hint (hidden := true) "Try `apply hne`, then `use x`."
  apply hne
  use x

/-!
# Conclusion

Excellent! Together with the earlier levels you now have both rules for negating quantifiers:

- `¬ ∀ x, P x` is equivalent to `∃ x, ¬ P x`;
- `¬ ∃ x, P x` is equivalent to `∀ x, ¬ P x`.

In the next world you will meet a tactic that applies these rules automatically.
-/
