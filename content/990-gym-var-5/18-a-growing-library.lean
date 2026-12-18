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
tags: sets induction indexed-families lists
family: One witness for both
---
-/

/-- Let $A_0 \subseteq A_1 \subseteq A_2 \subseteq \dots$ be subsets of $X$. If each of finitely many elements $x_1, \dots, x_k$ lies in some $A_n$, then there is one $n$ such that $A_n$ contains them all. -/
theorem var5_a_growing_library {X : Type} (A : ℕ → Set X) (hA : ∀ n, A n ⊆ A (n + 1)) (l : List X)
    (hl : ∀ x ∈ l, ∃ n, x ∈ A n) : ∃ n, ∀ x ∈ l, x ∈ A n := by
  hint (hidden := true) "For two elements, in $A_m$ and in $A_n$: which set contains both? Then think about $k$ elements."
  hint (hidden := true) "Show first that $A_m \\subseteq A_{m+k}$ for all $k$. Then induct on the list."
  hint (hidden := true) "Try `have mono : ∀ m k, A m ⊆ A (m + k) := by …`, then `induction l with`."
  have mono : ∀ m k, A m ⊆ A (m + k) := by
    intro m k
    induction k with
    | zero =>
      intro x hx
      exact hx
    | succ k ih =>
      intro x hx
      exact hA (m + k) (ih hx)
  induction l with
  | nil =>
    use 0
    intro x hx
    cases hx
  | cons a l ih =>
    obtain ⟨m, hm⟩ := hl a (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨n, hn⟩ := ih (fun x hx ↦ hl x (List.mem_cons.mpr (Or.inr hx)))
    use m + n
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · rw [e]
      exact mono m n hm
    · have k := mono n m (hn x e)
      rw [Nat.add_comm] at k
      exact k

/-!
# Conclusion
For infinitely many elements it fails: $A_n = \{0, \dots, n\}$ and all of $\mathbb{N}$.

# On paper
By induction on $k$, $A_m \subseteq A_{m+k}$. Now induct on the number of elements. For none, $n = 0$ works. Let $x_1 \in A_m$, and let $A_n$ contain $x_2, \dots, x_k$ by the hypothesis. Then $A_{m+n}$ contains $A_m$ and $A_n$, and so all of them.
-/
