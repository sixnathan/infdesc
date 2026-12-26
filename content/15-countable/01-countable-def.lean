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
id: countable.countable-def
title: What countable means
new_definitions: Countable
new_theorems: countable_iff_exists_injective
disabled_tactics: tauto omega
goal_form: intro hf
---

# Intro

**Definition.** A set $X$ is *countable* if its elements can be given distinct natural-number
labels: there is an injection $X \to \mathbb{N}$. Labels may skip numbers. For example
$\mathbb{Z}$ is countable (label $n \ge 0$ by $2n$ and $n < 0$ by $-2n - 1$), and $\mathbb{R}$ is
not. Lean writes `Countable α`, and

```
countable_iff_exists_injective α : Countable α ↔ ∃ f : α → ℕ, Function.Injective f
```

unfolds it.

> Finite sets count too: “countable” means finite or listable.
-/

/-- If $\alpha$ injects into $\mathbb{N}$, then $\alpha$ is countable. -/
theorem countable_countable_def {α : Type} (f : α → ℕ) :
    Function.Injective f → Countable α := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint "Which theorem says what `Countable α` means?"
  hint (hidden := true) "Rewrite with `countable_iff_exists_injective`."
  hint (hidden := true) "Try `rw [countable_iff_exists_injective]`."
  rw [countable_iff_exists_injective]
  hint "You need an injective function `α → ℕ`. Look at your hypotheses."
  hint (hidden := true) "Try `use f`."
  use f

/-!
# Conclusion

`use f` supplied the function, then noticed that `hf` proves the rest.

# On paper
A set is countable exactly when it admits an injection into $\mathbb{N}$. The given function $f : \alpha \to \mathbb{N}$ is such an injection, so $\alpha$ is countable.
-/
