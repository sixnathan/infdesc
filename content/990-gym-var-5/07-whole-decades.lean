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
id: gym-var-5.whole-decades
title: "Whole decades"
difficulty: 2
tags: preimages sets
family: Only what the map can see
needs: functions
---
-/

/-- For $A \subseteq \mathbb{N}$ the following are equivalent: (a) if $m \in A$ and $\lfloor m/10 \rfloor = \lfloor n/10 \rfloor$, then $n \in A$; (b) there is $B \subseteq \mathbb{N}$ such that for all $n$: $n \in A$ if and only if $\lfloor n/10 \rfloor \in B$. -/
theorem var5_whole_decades (A : Set ℕ) :
    (∀ m n, m / 10 = n / 10 → m ∈ A → n ∈ A) ↔ ∃ B : Set ℕ, ∀ n, n ∈ A ↔ n / 10 ∈ B := by
  hint (hidden := true) "For (a) $\\Rightarrow$ (b) you have to write down $B$. Which decades should be in it?"
  hint (hidden := true) "The decades that contain at least one element of $A$."
  hint (hidden := true) "Try `constructor`, `intro h`, `use {k | ∃ m ∈ A, m / 10 = k}`."
  constructor
  · intro h
    use {k | ∃ m ∈ A, m / 10 = k}
    intro n
    constructor
    · intro hn
      exact ⟨n, hn, rfl⟩
    · rintro ⟨m, hm, e⟩
      exact h m n e hm
  · rintro ⟨B, hB⟩ m n e hm
    rw [hB, ← e, ← hB]
    exact hm

/-!
# Conclusion
(b) says $A = f^{-1}[B]$ for $f(n) = \lfloor n/10 \rfloor$. The $B$ that works is $f[A]$.

# On paper
(a) $\Rightarrow$ (b): let $B = \{\lfloor m/10 \rfloor : m \in A\}$. If $n \in A$, then $\lfloor n/10 \rfloor \in B$. If $\lfloor n/10 \rfloor \in B$, then $\lfloor n/10 \rfloor = \lfloor m/10 \rfloor$ for some $m \in A$, and $n \in A$ by (a). (b) $\Rightarrow$ (a): let $m \in A$ have the same decade as $n$. Then $\lfloor n/10 \rfloor = \lfloor m/10 \rfloor \in B$, so $n \in A$.
-/
