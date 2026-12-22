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
id: relations.antisymmetric
title: Antisymmetry
new_definitions: IsAntisymmetric
new_theorems: Nat.dvd_antisymm
disabled_tactics: decide omega simp
---

# Intro

**Definition.** $R$ is *antisymmetric* if two different elements are never related both ways:
$\forall x, y,\ (x \mathrel{R} y \wedge y \mathrel{R} x) \Rightarrow x = y$. It is not the opposite of
symmetric: $=$ is both. In Lean:

```
IsAntisymmetric R := ∀ x y, R x y → R y x → x = y
```

`≤` and `⊆` are antisymmetric, and so is `∣` on `ℕ`:
`Nat.dvd_antisymm : m ∣ n → n ∣ m → m = n`.

> On `ℤ` it fails: `2 ∣ -2` and `-2 ∣ 2`.
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- `R` is symmetric: if `x` is related to `y`, then `y` is related to `x`. -/
def IsSymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x

/-- `R` is transitive: if `x` is related to `y` and `y` to `z`, then `x` is related to `z`. -/
def IsTransitive {α : Type*} (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z

/-- `R` is antisymmetric: if `x` and `y` are related both ways, then `x = y`. -/
def IsAntisymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x → x = y

/-- Divisibility on $\mathbb{N}$ is antisymmetric. -/
theorem relations_antisymmetric : IsAntisymmetric (fun a b : ℕ => a ∣ b) := by
  hint "Unfold what antisymmetry asks for."
  hint (hidden := true) "Try `intro a b hab hba`."
  intro a b hab hba
  hint "A new theorem in your inventory does exactly this."
  hint (hidden := true) "`Nat.dvd_antisymm` turns `m ∣ n` and `n ∣ m` into `m = n`."
  hint (hidden := true) "Try `exact Nat.dvd_antisymm hab hba`."
  exact Nat.dvd_antisymm hab hba

/-!
# Conclusion

Reflexive, antisymmetric and transitive together make a *partial order*, like `∣` on `ℕ`. The Orders world studies them.

# On paper
Let $a, b \in \mathbb{N}$ with $a \mid b$ and $b \mid a$. If $b = 0$, then $b \mid a$ gives $a = 0 = b$. Otherwise $b = ak$ for some $k$, and $b \ne 0$ forces $a \ne 0$ and $k \ge 1$, so $a \le b$. Likewise $a = bl$ with $a \ne 0$ forces $l \ge 1$, so $b \le a$. Hence $a = b$.
-/
