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
id: gym-var-5.a-growing-library
title: "A growing library"
difficulty: 3
tags: indexed-families induction
family: One witness for both
needs: set-operations induction
goal_form: intro hA x k hx
---
-/

/-- Let $A_0 \subseteq A_1 \subseteq A_2 \subseteq \dots$ be subsets of $X$. If each of finitely many elements $x_0, \dots, x_{k-1}$ lies in some $A_n$, then there is one $n$ such that $A_n$ contains them all. -/
theorem var5_a_growing_library {X : Type} (A : ℕ → Set X) :
    (∀ n, A n ⊆ A (n + 1)) → ∀ (x : ℕ → X), ∀ k : ℕ, (∀ i < k, ∃ n, x i ∈ A n) → ∃ n, ∀ i < k, x i ∈ A n := by
  hint (hidden := true) "Try `intro hA x k hx`."
  intro hA x k hx
  hint (hidden := true) "For two elements, in $A_m$ and in $A_n$: which set contains both? Then think about $k$ elements."
  hint (hidden := true) "Show first that $A_m \\subseteq A_{m+p}$ for all $p$. Then induct on $k$."
  hint (hidden := true) "Try `have mono : ∀ m p, A m ⊆ A (m + p) := by …`, then `induction k with`."
  have mono : ∀ m p, A m ⊆ A (m + p) := by
    intro m p
    induction p with
    | zero =>
      intro y hy
      exact hy
    | succ p ih =>
      intro y hy
      exact hA (m + p) (ih hy)
  induction k with
  | zero =>
    use 0
    intro i hi
    omega
  | succ k ih =>
    obtain ⟨m, hm⟩ := hx k (by omega)
    obtain ⟨n, hn⟩ := ih (fun i hi ↦ hx i (by omega))
    use m + n
    intro i hi
    by_cases e : i = k
    · rw [e]
      exact mono m n hm
    · have h := mono n m (hn i (by omega))
      have e2 : n + m = m + n := by omega
      rw [e2] at h
      exact h

/-!
# Conclusion
For infinitely many elements it fails: $A_n = \{0, \dots, n\}$ and all of $\mathbb{N}$.

# On paper
By induction on $p$, $A_m \subseteq A_{m+p}$. Now induct on the number $k$ of elements. For none, $n = 0$ works. Let $x_k \in A_m$, and let $A_n$ contain $x_0, \dots, x_{k-1}$ by the induction hypothesis. Then $A_{m+n}$ contains $A_m$ and $A_n$, and so all of them.
-/
