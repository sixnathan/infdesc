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
id: tutorial.unicode
title: Typing symbols
---

# Intro

Lean uses symbols that are not on your keyboard. Type a backslash and a short name, and the
editor replaces it as you go:

| type | get |
|---|---|
| `\to` or `\r` | → |
| `\and`, `\or`, `\not` | ∧, ∨, ¬ |
| `\1`, `\2`, `\3` | ₁, ₂, ₃ |
| `\.` | · |

So `h\1` becomes `h₁`. (Plain `->` also works for →.)

In this level the hypotheses are called `h₁` and `h₂`, so you will have to type subscripts.
The goal also needs an `intro` first.
-/


/-- If $Q \Rightarrow R$ and $P \Rightarrow Q$ hold, then $P \Rightarrow R$ holds. -/
theorem tutorial_unicode (P Q R : Prop) (h₁ : Q → R) (h₂ : P → Q) : P → R := by
  hint "The goal is an implication. What comes first?"
  hint (hidden := true) "Assume `P`."
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "Which hypothesis ends in `R`? Type its name as `h\\1`."
  hint (hidden := true) "`h₁` reduces `R` to `Q`."
  hint (hidden := true) "Try `apply h₁` (typed `apply h\\1`)."
  apply h₁
  hint "Which hypothesis ends in `Q`?"
  hint (hidden := true) "`h₂` reduces `Q` to `P`, and `{hp}` proves `P`."
  hint (hidden := true) "Try `exact h₂ {hp}`."
  exact h₂ hp

/-!
# Conclusion

Implication is *transitive*: from $P \Rightarrow Q$ and $Q \Rightarrow R$ follows
$P \Rightarrow R$.

# On paper

Assume $P$. Since $P \Rightarrow Q$, we have $Q$, and since $Q \Rightarrow R$, we have $R$.
Hence $P \Rightarrow R$.
-/
