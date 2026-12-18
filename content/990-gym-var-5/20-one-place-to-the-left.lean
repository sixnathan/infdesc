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
id: gym-var-5.one-place-to-the-left
title: "One place to the left"
difficulty: 2
tags: sequences functions inverses injective surjective
family: Undoing a step
---
-/

/-- Leaves out the first term. -/
def dropFirst (s : ℕ → ℕ) : ℕ → ℕ := fun n ↦ s (n + 1)

/-- Puts `a` in front. -/
def push (a : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => s n

/-- For a sequence $s = (s_0, s_1, s_2, \dots)$ of natural numbers let $D(s) = (s_1, s_2, \dots)$, and for $a \in \mathbb{N}$ let $E_a(s) = (a, s_0, s_1, \dots)$. Then $D(E_a(s)) = s$. $D$ is surjective but not injective. $E_a$ is injective but not surjective. -/
theorem var5_one_place_to_the_left :
    (∀ a s, dropFirst (push a s) = s) ∧
    (Function.Surjective dropFirst ∧ ¬ Function.Injective dropFirst) ∧
    ∀ a, Function.Injective (push a) ∧ ¬ Function.Surjective (push a) := by
  hint (hidden := true) "What does $D$ forget? What can $E_a$ never produce?"
  hint (hidden := true) "$D$ forgets the first term. Every sequence that $E_a$ produces starts with $a$."
  hint (hidden := true) "Two sequences that differ only at the start: `push 0 (fun _ ↦ 0)` and `push 1 (fun _ ↦ 0)`."
  hint (hidden := true) "Try `refine ⟨?_, ⟨?_, ?_⟩, ?_⟩`. `congrFun h n` evaluates an equation between sequences at `n`."
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro a s
    rfl
  · intro s
    exact ⟨push 0 s, rfl⟩
  · intro h
    have e : dropFirst (push 0 (fun _ ↦ 0)) = dropFirst (push 1 (fun _ ↦ 0)) := rfl
    have k : 0 = 1 := congrFun (h e) 0
    omega
  · intro a
    constructor
    · intro s t e
      funext n
      exact congrFun e (n + 1)
    · intro h
      obtain ⟨s, hs⟩ := h (fun _ ↦ a + 1)
      have k : a = a + 1 := congrFun hs 0
      omega

/-!
# Conclusion
On a finite set, $g \circ f = \mathrm{id}$ for $f, g : X \to X$ makes both bijections. Sequences leave room for a difference.

# On paper
$D$ takes away the term that $E_a$ added, so $D(E_a(s)) = s$. *$D$ surjective:* $s = D(E_0(s))$. *Not injective:* $(0,0,0,\dots)$ and $(1,0,0,\dots)$ both go to $(0,0,\dots)$. *$E_a$ injective:* if $E_a(s) = E_a(t)$, apply $D$. *Not surjective:* $(a+1, a+1, \dots)$ does not start with $a$.
-/
