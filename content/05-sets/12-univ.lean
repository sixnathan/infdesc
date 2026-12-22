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
id: sets.univ
title: The universal set
new_theorems: Set.mem_univ
new_definitions: Set.univ
---

# Intro

**Definition.** The *universal set* of a type $\alpha$ contains every object of type $\alpha$:
$x \in \mathrm{univ}$ holds for every $x$. Every set of elements of $\alpha$ is a subset of it.
Lean writes `Set.univ`, and `Set.mem_univ x` proves `x ∈ Set.univ`.

Plain `simp` uses every lemma Mathlib tags as a simplification, including `Set.mem_univ` and
`Set.mem_ofPred_eq`. It is powerful but unpredictable: tidy routine steps with it, then finish by
hand.
-/

/-- Every object either has property $P$ or doesn't: $\{x \mid P(x) \vee \neg P(x)\}$ is the universal set. -/
theorem sets_univ {α : Type} (P : α → Prop) : {x | P x ∨ ¬P x} = Set.univ := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Try `ext x`."
  ext x
  hint "Which new tactic does routine unfolding for you?"
  hint (hidden := true) "Try `simp`."
  simp
  hint "What's left is a law of logic. Which one?"
  hint (hidden := true) "The law of excluded middle."
  hint (hidden := true) "Try `tauto`."
  tauto

/-!
# Conclusion

`simp` turned `x ∈ Set.univ` into `True`. Tidy with `simp`, finish with logic: a pattern worth
keeping.

# On paper
By extensionality, it suffices to show that every $x$ lies in both sets or in neither. Every $x$ lies in the universal set. And every $x$ lies in $\{x \mid P(x) \vee \neg P(x)\}$, because $P(x) \vee \neg P(x)$ holds by the law of excluded middle. So the two sets have the same elements, and are equal.
-/
