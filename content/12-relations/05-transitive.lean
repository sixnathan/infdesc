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
id: relations.transitive
title: Transitivity
new_definitions: IsTransitive
disabled_tactics: decide omega simp
---

# Intro

**Definition.** $R$ is *transitive* if relations chain together:
$\forall x, y, z,\ (x \mathrel{R} y \wedge y \mathrel{R} z) \Rightarrow x \mathrel{R} z$. In Lean:

```
IsTransitive R := ∀ x y z, R x y → R y z → R x z
```

`=`, `≤`, `<` and `⊆` are transitive; “is a parent of” is not.
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- `R` is symmetric: if `x` is related to `y`, then `y` is related to `x`. -/
def IsSymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x

/-- `R` is transitive: if `x` is related to `y` and `y` to `z`, then `x` is related to `z`. -/
def IsTransitive {α : Type*} (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z

/-- Divisibility on $\mathbb{Z}$ is transitive. -/
theorem relations_transitive : IsTransitive (fun a b : ℤ => a ∣ b) := by
  hint "Introduce everything, and take both divisibility facts apart."
  hint (hidden := true) "`rintro` introduces and destructures in one go."
  hint (hidden := true) "Try `rintro a b c ⟨k, hk⟩ ⟨l, hl⟩`."
  rintro a b c ⟨k, hk⟩ ⟨l, hl⟩
  hint "Which multiplier takes `a` to `c`?"
  hint (hidden := true) "`c = b * l = (a * k) * l`."
  hint (hidden := true) "Try `use k * l`."
  use k * l
  hint "Substitute what you know about `c` and `b`."
  hint (hidden := true) "Rewrite with `hl` and `hk`, then use `ring`."
  hint (hidden := true) "Try `rw [hl, hk]`, then `ring`."
  rw [hl, hk]
  ring

/-!
# On paper
Let $a, b, c \in \mathbb{Z}$ with $a \mid b$ and $b \mid c$, say $b = ak$ and $c = bl$ with $k, l \in \mathbb{Z}$. Then $c = (ak)l = a(kl)$, and $kl \in \mathbb{Z}$, so $a \mid c$. Hence divisibility is transitive.
-/
