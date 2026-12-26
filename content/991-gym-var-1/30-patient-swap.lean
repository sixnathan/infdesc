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
id: gym-var-1.patient-swap
title: "Swapping slowly"
difficulty: 3
tags: quantifiers induction
family: The order of the quantifiers
needs: injections peano
goal_form: intro h
---
-/

/-- For each $i \in \mathbb{N}$ let $P_i$ be a property of natural numbers which holds for all sufficiently large $n$. Then there is a function $f : \mathbb{N} \to \mathbb{N}$ with $f(n) \to \infty$ (for every $c$, $f(n) \geq c$ for all sufficiently large $n$) such that for every $n$, the first $f(n)$ properties $P_0, \dots, P_{f(n)-1}$ all hold for $n$. -/
theorem gym_var1_patient_swap (P : ℕ → ℕ → Prop) :
    (∀ i, ∃ N, ∀ n ≥ N, P i n) → ∃ f : ℕ → ℕ, (∀ c, ∃ N, ∀ n ≥ N, c ≤ f n) ∧ ∀ n, ∀ i < f n, P i n := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "For a fixed $n$, which values $f(n)$ are allowed? Which of them is best? Is there a best one?"
  hint (hidden := true) "If all $P_i$ hold for $n$, every value is allowed and there is no largest. Limit the choice: let $f(n)$ be the largest allowed value that is at most $n$."
  hint (hidden := true) "To see $f(n) \\geq c$ for large $n$: a single $N$ serves $P_0, \\dots, P_{c-1}$. If $n \\geq N$ and $n \\geq c$, then $c$ itself is an allowed value."
  hint (hidden := true) "First prove that a largest allowed value exists below any bound $m$, by induction on $m$: `have best : ∀ n m, ∃ k ≤ m, (∀ i < k, P i n) ∧ ∀ j ≤ m, (∀ i < j, P i n) → j ≤ k`. Then use it with $m = n$ and `choose`."
  have best : ∀ n m, ∃ k ≤ m, (∀ i < k, P i n) ∧ ∀ j ≤ m, (∀ i < j, P i n) → j ≤ k := by
    intro n m
    induction m with
    | zero =>
      use 0
      refine ⟨le_refl 0, ?_, ?_⟩
      · intro i hi
        omega
      · intro j hj _
        exact hj
    | succ m ih =>
      by_cases hm : ∀ i < m + 1, P i n
      · use m + 1
        exact ⟨le_refl _, hm, fun j hj _ => hj⟩
      · obtain ⟨k, hkm, hk, hmax⟩ := ih
        use k
        refine ⟨by omega, hk, ?_⟩
        intro j hj hPj
        by_cases hjm : j = m + 1
        · exfalso
          apply hm
          rw [← hjm]
          exact hPj
        · exact hmax j (by omega) hPj
  have common : ∀ c, ∃ N, ∀ n ≥ N, ∀ i < c, P i n := by
    intro c
    induction c with
    | zero =>
      use 0
      intro n _ i hi
      omega
    | succ c ih =>
      obtain ⟨N₁, h₁⟩ := ih
      obtain ⟨N₂, h₂⟩ := h c
      use N₁ + N₂
      intro n hn i hi
      by_cases hic : i < c
      · exact h₁ n (by omega) i hic
      · have hic' : i = c := by omega
        rw [hic']
        exact h₂ n (by omega)
  have diag : ∀ n, ∃ k ≤ n, (∀ i < k, P i n) ∧ ∀ j ≤ n, (∀ i < j, P i n) → j ≤ k :=
    fun n => best n n
  choose f hfn hf hmax using diag
  use f
  constructor
  · intro c
    obtain ⟨N, hN⟩ := common c
    use N + c
    intro n hn
    exact hmax n c (by omega) (hN n (by omega))
  · exact hf

/-!
# Conclusion
For infinitely many conditions no single threshold exists, but the swap can be done *gradually*: at time $n$ guarantee only the first $f(n)$ conditions, and let $f$ grow. The finite swap gives the growth; the new idea is to take the largest safe value.

# On paper
Call $k$ *allowed* for $n$ if $k \leq n$ and $P_0, \dots, P_{k-1}$ all hold for $n$. The number $0$ is allowed for every $n$, and allowed numbers are at most $n$. So there is a largest allowed number, and we let $f(n)$ be that number. By definition $P_i$ holds for $n$ whenever $i < f(n)$.

*$f(n) \to \infty$.* Let $c \in \mathbb{N}$. For each $i < c$ choose $N_i$ such that $P_i$ holds for all $n \geq N_i$, and let $N$ be the maximum of $c$ and the finitely many $N_i$. Let $n \geq N$. Then $c \leq n$, and $P_0, \dots, P_{c-1}$ hold for $n$. So $c$ is allowed for $n$, and $f(n) \geq c$ because $f(n)$ is the largest allowed number.
-/
