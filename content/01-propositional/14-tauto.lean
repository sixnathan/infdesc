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
id: propositional.tauto
title: Tautologies
new_tactics: tauto
---

# Intro

A *tautology* is a propositional formula that is true whatever the truth values of its
variables. The book checks tautologies with *truth tables*: list every combination of truth
values and check the formula is true in each row.

Checking truth tables is mechanical, so Lean can do it for you. The `tauto` tactic proves any
goal that follows from the hypotheses by propositional logic alone (∧, ∨, →, ¬, ↔, True,
False).

The statement below is *Peirce's law*. It is hard to prove by hand, but it is a tautology:
try a truth table on paper with the two variables `p` and `q`.
-/

/-- Peirce's law: $((p \Rightarrow q) \Rightarrow p) \Rightarrow p$. -/
theorem propositional_tauto (p q : Prop) : ((p → q) → p) → p := by
  hint "What kind of formula is this, and what in this level deals with such formulas?"
  hint (hidden := true) "This is a tautology, so `tauto` can prove it."
  hint (hidden := true) "Try `tauto`."
  tauto

/-!
# Conclusion

`tauto` is a powerful tool, so later levels sometimes switch it off to make you practise the
moves it automates. It also knows nothing about quantifiers (∀, ∃) beyond what pure
propositional reasoning gives, and nothing about numbers. Those come next.
-/
