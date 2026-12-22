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
id: division.dvd-intro
title: What "divides" means
disabled_tactics: decide norm_num omega simp
---

# Intro

**Definition.** For integers $a$ and $b$, $a$ *divides* $b$, written $a \mid b$, if $b = ak$
for some integer $k$. So $a \mid b$ is an existence statement in disguise:
$\exists k \in \mathbb{Z},\ b = ak$. For example $4 \mid -12$ (take $k = -3$) and $4 \nmid 6$. And
$a \mid b$ is a statement, while $a / b$ is a number.

Type `\mid` for ∣. It is not the keyboard's `|`.
-/

/-- $6$ divides $42$. -/
theorem division_dvd_intro : (6 : ℤ) ∣ 42 := by
  hint "`6 ∣ 42` is an existence statement. How do you prove one?"
  hint (hidden := true) "Name a witness `k` with `42 = 6 * k`."
  hint (hidden := true) "Try `use 7`."
  use 7
  hint "Both sides now compute to the same number."
  hint (hidden := true) "Try `rfl`."
  rfl

/-!
# Conclusion

Proving `a ∣ b` means `use`. Using `h : a ∣ b` means `obtain ⟨k, hk⟩ := h`.

# On paper

We have $42 = 6 \cdot 7$ and $7$ is an integer, so $6 \mid 42$ by the definition of divisibility.
-/
