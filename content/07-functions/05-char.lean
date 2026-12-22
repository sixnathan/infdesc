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
id: functions.char
title: Characteristic functions
new_theorems: ite_eq_left ite_eq_right
new_definitions: χ
---

# Intro

**Definition.** For $A \subseteq X$, the *characteristic function* $\chi_A \colon X \to \{0, 1\}$
records membership: $\chi_A(x) = 1$ if $x \in A$, and $\chi_A(x) = 0$ if $x \notin A$. For example,
with $A$ the even numbers, $\chi_A(4) = 1$ and $\chi_A(7) = 0$. A set and its characteristic
function carry the same information. In Lean, `χ A : X → ℕ` is

```
χ A x = if x ∈ A then 1 else 0
```

Type `\chi` for χ.

`unfold χ` shows the `if`, and `by_cases h : x ∈ A` splits into cases. Then
`rw [ite_eq_left h]` picks the first branch, or `rw [ite_eq_right h]` the second when
`h : x ∉ A`.
-/

open Classical in
/-- The characteristic function of a set `A`: `1` on `A` and `0` elsewhere. -/
noncomputable def χ {X : Type} (A : Set X) (x : X) : ℕ := if x ∈ A then 1 else 0

/-- $\chi_A(x) = 1$ if and only if $x \in A$. -/
theorem functions_char {X : Type} (A : Set X) (x : X) : χ A x = 1 ↔ x ∈ A := by
  hint "What is `χ A x`, really?"
  hint (hidden := true) "Try `unfold χ`."
  unfold χ
  hint "The `if` depends on something unknown. What can you split on?"
  hint (hidden := true) "Split on whether `x ∈ A`."
  hint (hidden := true) "Try `by_cases h : x ∈ A`."
  by_cases h : x ∈ A
  · hint "Here `x ∈ A`. Which branch does the `if` take?"
    hint (hidden := true) "It picks `1`. Rewrite with `ite_eq_left`."
    hint (hidden := true) "Try `rw [ite_eq_left h]`."
    rw [ite_eq_left h]
    hint (hidden := true) "Both sides are true. Try `exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩`."
    constructor
    · intro _
      exact h
    · intro _
      rfl
  · hint "Here `x ∉ A`. Which branch does the `if` take?"
    hint (hidden := true) "It picks `0`. Rewrite with `ite_eq_right`."
    hint (hidden := true) "Try `rw [ite_eq_right h]`."
    rw [ite_eq_right h]
    hint "Are the two sides true or false?"
    hint (hidden := true) "Both are false. Try `constructor`."
    constructor
    · intro h0
      hint "What's wrong with `h0`?"
      hint (hidden := true) "Try `norm_num at h0`."
      norm_num at h0
    · intro hx
      hint "Two hypotheses contradict each other."
      hint (hidden := true) "Try `exact absurd hx h`."
      exact absurd hx h

/-!
# Conclusion

Characteristic functions turn questions about sets into arithmetic.

# On paper

We split into cases according to whether $x \in A$.

If $x \in A$, then $\chi_A(x) = 1$ by definition, so both sides of the equivalence are true.

If $x \notin A$, then $\chi_A(x) = 0 \ne 1$, so both sides are false.

In either case the two statements have the same truth value, so $\chi_A(x) = 1 \iff x \in A$.
-/
