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
id: functions.preimage
title: Preimages
new_tactics: change
new_theorems: Set.mem_preimage Set.preimage_inter
disabled_theorems: Set.preimage_inter
new_definitions: Set.preimage
disabled_tactics: simp norm_num tauto constructor rfl
---

# Intro

**Definition.** Let $f \colon X \to Y$ and $B \subseteq Y$. The *preimage* of $B$ is the set of
inputs that $f$ sends into $B$:
$$f^{-1}[B] = \{x \in X \mid f(x) \in B\}$$
that is,
$$x \in f^{-1}[B] \iff f(x) \in B$$
No inverse function is involved: every $f$ has preimages. For example, with $f(x) = x^2$ on
$\mathbb{Z}$, $f^{-1}[\{4, 5\}] = \{-2, 2\}$ and $f^{-1}[\{-1\}] = \varnothing$. Lean writes
`f ⁻¹' B`, and `x ∈ f ⁻¹' B` is `f x ∈ B` by definition.

Type `\-1'` for ⁻¹'.

```
change f x ∈ B
```

replaces the goal by a statement equal to it *by definition*. Lean checks that the two agree.
-/

/-- $f^{-1}[B \cap C] = f^{-1}[B] \cap f^{-1}[C]$. -/
theorem functions_preimage_inter {X Y : Type} (f : X → Y) (B C : Set Y) :
    f ⁻¹' (B ∩ C) = f ⁻¹' B ∩ f ⁻¹' C := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Try `ext x`."
  ext x
  hint "What does each membership mean? Restate the goal plainly."
  hint (hidden := true) "Use `change`. Both sides are statements about `f x`."
  hint (hidden := true) "Try `change f x ∈ B ∩ C ↔ f x ∈ B ∧ f x ∈ C`."
  change f x ∈ B ∩ C ↔ f x ∈ B ∧ f x ∈ C
  hint "Have you seen a theorem that says exactly this?"
  hint (hidden := true) "Try `rw [Set.mem_inter_iff]`."
  rw [Set.mem_inter_iff]

/-!
# Conclusion

Preimages preserve `∩`, `∪` and complements. Images preserve only `∪`.

# On paper

Let $x \in X$. Unfolding the definitions of preimage and intersection,
$$x \in f^{-1}[B \cap C] \iff f(x) \in B \cap C \iff f(x) \in B \wedge f(x) \in C,$$
and the last statement says exactly that $x \in f^{-1}[B]$ and $x \in f^{-1}[C]$, that is, $x \in f^{-1}[B] \cap f^{-1}[C]$. The two sets have the same elements, so they are equal.
-/
