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
id: gym-var-4.splitting-heaps
title: "Splitting heaps"
family: What a single move does
difficulty: 2
tags: invariants processes
needs: inductive-sets
---
-/

/-- `Reach l`: the heaps, listed from left to right, can have the sizes in `l`. -/
inductive Reach : List ℕ → Prop
  | start : Reach [1001]
  | split {l r : List ℕ} {a b : ℕ} : Reach (l ++ (a + b + 1) :: r) → Reach (l ++ a :: b :: r)

/-- On a table there is one heap of $1001$ stones. A move: choose a non-empty heap, throw away one of its stones, and split the rest into two heaps (which may be empty). It is impossible that at some moment there are only heaps of exactly $3$ stones. -/
theorem gym_var_4_splitting_heaps (k : ℕ) : ¬ Reach (List.replicate k 3) := by
  hint (hidden := true) "The number of stones changes and the number of heaps changes. Compare the two changes."
  hint (hidden := true) "Each move removes one stone and creates one heap, so stones + heaps is always $1002$. With $k$ heaps of $3$ stones it would be $4k$."
  hint (hidden := true) "Show `∀ l, Reach l → l.sum + l.length = 1002` by induction on the derivation; `simp` evaluates the sum and the length of `l ++ a :: r`."
  hint (hidden := true) "Try `have inv : ∀ l, Reach l → l.sum + l.length = 1002 := by`."
  have inv : ∀ l, Reach l → l.sum + l.length = 1002 := by
    intro l h
    induction h with
    | start => rfl
    | split _ ih =>
      simp at ih ⊢
      omega
  intro h
  have h1 := inv _ h
  simp at h1
  omega

/-!
# Conclusion
The moves can be made in a great many orders, yet one number never changes. That is the plainest form of the idea: attach a number to each position, and watch what a single move does to it.

# On paper
Let $s$ be the total number of stones and $h$ the number of heaps. At the start $s + h = 1001 + 1 = 1002$.

A move takes one heap of $a + b + 1$ stones and replaces it by heaps of $a$ and $b$ stones. So $s$ drops by $1$ and $h$ grows by $1$, and $s + h$ does not change. By induction on the number of moves, $s + h = 1002$ at every moment.

Suppose that at some moment there are $k$ heaps and each has exactly $3$ stones. Then $s + h = 3k + k = 4k$, so $4k = 1002$. But $1002 = 4 \cdot 250 + 2$ is not divisible by $4$, a contradiction.
-/
