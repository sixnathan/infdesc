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

A *tautology* is true whatever truth values its variables take. The book checks one with a
*truth table*, a mechanical job that Lean can do.

```
tauto
```

proves any goal that follows from the hypotheses by propositional logic alone.

> Peirce's law is hard by hand. Try its truth table on paper.
-/

/-- Peirce's law: $((p \Rightarrow q) \Rightarrow p) \Rightarrow p$. -/
theorem propositional_tauto (p q : Prop) : ((p → q) → p) → p := by
  hint "What kind of formula is this? What handles such formulas?"
  hint (hidden := true) "It is a tautology, so `tauto` proves it."
  hint (hidden := true) "Try `tauto`."
  tauto

/-!
# Conclusion

Later levels sometimes switch `tauto` off so you practise its moves by hand. It knows nothing
about numbers, and about ∀ and ∃ only what propositional logic gives.

# On paper

Assume $(p \Rightarrow q) \Rightarrow p$; we prove $p$. By the law of excluded middle, either $p$ or $\neg p$. If $p$, we are done.

Suppose $\neg p$. Then $p \Rightarrow q$ holds: if $p$ were true it would contradict $\neg p$, and from a contradiction $q$ follows. Applying the hypothesis to $p \Rightarrow q$ now gives $p$. So $p$ holds in this case too (indeed the case is impossible).

Hence $p$, and the implication is proved.
-/
