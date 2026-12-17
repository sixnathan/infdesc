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
id: gym-var-3.one-sequence-for-all
title: One sequence for all
difficulty: 3
tags: pigeonhole infinite-sets sequences
family: The pigeonhole principle
---
-/

/-- For each $j \in \mathbb{N}$ let $c_j$ be a colouring of $\mathbb{N}$ with finitely many ($k_j$) colours. There is a single sequence $g(0) < g(1) < g(2) < \cdots$ of naturals such that for every $j$ the sequence $c_j(g(0)), c_j(g(1)), \ldots$ is eventually constant. -/
theorem var3_one_sequence_for_all (k : ℕ → ℕ) (c : (j : ℕ) → ℕ → Fin (k j)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ j, ∃ N v, ∀ n ≥ N, c j (g n) = v := by
  hint (hidden := true) "Start with one colouring: which infinite set would you keep? Then treat the second colouring, without spoiling the first."
  hint (hidden := true) "Build infinite sets $\\mathbb{N} = S_0 \\supseteq S_1 \\supseteq \\cdots$ with $c_j$ constant on $S_{j+1}$. Their intersection may be empty, so do not look for $g$ inside one set."
  hint (hidden := true) "Choose $g(n) \\in S_n$ with $g(n) > g(n-1)$. From $n = j + 1$ on, $g(n) \\in S_n \\subseteq S_{j+1}$."
  hint (hidden := true) "Try proving the step first: `have step : ∀ j (S : {S : Set ℕ // S.Infinite}), ∃ T : {S : Set ℕ // S.Infinite}, T.1 ⊆ S.1 ∧ ∃ v, ∀ x ∈ T.1, c j x = v`, by contradiction with `Set.finite_iUnion`. Then use `choose`, and `Nat.rec` for the sequences."
  have step : ∀ j (S : {S : Set ℕ // S.Infinite}), ∃ T : {S : Set ℕ // S.Infinite},
      T.1 ⊆ S.1 ∧ ∃ v, ∀ x ∈ T.1, c j x = v := by
    intro j S
    by_contra hno
    have hfin : ∀ v, (S.1 ∩ {x | c j x = v}).Finite := by
      intro v
      by_contra hv
      exact hno ⟨⟨_, hv⟩, Set.inter_subset_left, v, fun x hx => hx.2⟩
    apply S.2
    apply (Set.finite_iUnion hfin).subset
    intro x hx
    exact Set.mem_iUnion.mpr ⟨c j x, hx, rfl⟩
  choose next hsub hconst using step
  obtain ⟨S, hS⟩ : ∃ S : ℕ → {S : Set ℕ // S.Infinite}, ∀ j, S (j + 1) = next j (S j) :=
    ⟨fun n => Nat.rec ⟨Set.univ, Set.infinite_univ⟩ next n, fun j => rfl⟩
  have hdec : ∀ j n, j ≤ n → (S n).1 ⊆ (S j).1 := by
    intro j n hjn
    induction n, hjn using Nat.le_induction with
    | base => exact Set.Subset.refl _
    | succ n _ ih =>
      rw [hS n]
      exact Set.Subset.trans (hsub n (S n)) ih
  have hbig : ∀ n m, ∃ x ∈ (S n).1, m < x := fun n m => (S n).2.exists_gt m
  choose pick hmem hlt using hbig
  obtain ⟨g, hg0, hg⟩ : ∃ g : ℕ → ℕ, g 0 = pick 0 0 ∧ ∀ n, g (n + 1) = pick (n + 1) (g n) :=
    ⟨fun n => Nat.rec (pick 0 0) (fun n y => pick (n + 1) y) n, rfl, fun n => rfl⟩
  have hgS : ∀ n, g n ∈ (S n).1 := by
    intro n
    cases n with
    | zero => rw [hg0]; exact hmem 0 0
    | succ n => rw [hg n]; exact hmem _ _
  refine ⟨g, strictMono_nat_of_lt_succ (fun n => by rw [hg n]; exact hlt _ _), fun j => ?_⟩
  obtain ⟨v, hv⟩ := hconst j (S j)
  refine ⟨j + 1, v, fun n hn => hv _ ?_⟩
  rw [← hS j]
  exact hdec (j + 1) n hn (hgS n)

/-!
# Conclusion
Boxes still finite, but infinitely many objects: one box is infinite. New is the second idea, a diagonal choice, which handles infinitely many colourings at once. This argument returns in analysis as a compactness proof.

# On paper
**Step.** If $S \subseteq \mathbb{N}$ is infinite and $c$ colours $\mathbb{N}$ with finitely many colours, then $c$ is constant on some infinite $T \subseteq S$: otherwise $S$ would be the union of the finitely many finite sets $\{x \in S \mid c(x) = v\}$, hence finite.

Let $S_0 = \mathbb{N}$ and, given the infinite set $S_j$, use the step to choose an infinite $S_{j+1} \subseteq S_j$ on which $c_j$ is constant, with value $v_j$.

Choose $g(0) \in S_0$, and given $g(n)$ choose $g(n+1) \in S_{n+1}$ with $g(n+1) > g(n)$; this is possible because the infinite set $S_{n+1}$ has no upper bound. Then $g$ is strictly increasing and $g(n) \in S_n$ for all $n$.

Fix $j$. For every $n \ge j + 1$ we have $g(n) \in S_n \subseteq S_{j+1}$, because the sets decrease. So $c_j(g(n)) = v_j$ for all $n \ge j + 1$: the sequence $c_j(g(0)), c_j(g(1)), \ldots$ is eventually constant.
-/
