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
id: sets.set-builder
title: Set-builder notation
new_theorems: Set.mem_ofPred_eq
new_definitions: Set.ofPred
disabled_tactics: tauto
goal_form: intro h
---

# Intro

**Definition.** For a property $P$, the set $\{x \mid P(x)\}$ has as elements exactly the objects
with property $P$: $a \in \{x \mid P(x)\}$ holds precisely when $P(a)$ holds. For example
$5 \in \{n \mid n > 3\}$ because $5 > 3$, and $2 \notin \{n \mid n > 3\}$. The theorem
`Set.mem_ofPred_eq` says `(a ∈ {x | P x}) = P a`, so you can rewrite with it:

```
rw [Set.mem_ofPred_eq] at hb
```

turns `hb : b ∈ {n | n > 3}` into `hb : b > 3`. Without `at`, it rewrites the goal.

Type `\in` for ∈.
-/

/-- If `a` has property `P`, then `a ∈ {x | P x}`. -/
theorem sets_mem_ofPred {α : Type} (P : α → Prop) (a : α) :
    P a → a ∈ {x | P x} := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Which theorem unfolds membership in `{x | P x}`?"
  hint (hidden := true) "Rewrite the goal with `Set.mem_ofPred_eq`."
  hint (hidden := true) "Try `rw [Set.mem_ofPred_eq]`."
  rw [Set.mem_ofPred_eq]
  hint "Compare the goal with your hypotheses."
  hint (hidden := true) "Try `exact h`."
  exact h

/-!
# Conclusion

Lean sees through the definition, so `exact h` works without the rewrite. The `rw` makes
the step visible, which helps in longer proofs.

# On paper
By definition of set-builder notation, $a \in \{x \mid P(x)\}$ means exactly that $P(a)$ holds, which is our hypothesis.
-/
