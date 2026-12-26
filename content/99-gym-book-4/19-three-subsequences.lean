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
id: gym-book-4.three-subsequences
title: "Even, odd and every-third terms"
difficulty: 3
tags: sequences convergence
needs: convergence inequalities
goal_form: intro h₁ h₂ h₃
---

# Intro

$x_n \to L$ is `ConvergesTo x L`: for every $\varepsilon > 0$ there is $N$ with $|x_n - L| < \varepsilon$ for all $n \ge N$. The book asks whether $(x_n)$ must converge; it must.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $(x_{2n})$, $(x_{2n+1})$ and $(x_{3n})$ all converge, then $(x_n)$ converges. (Book, Exercise 9.E.23) -/
theorem book4_three_subsequences (x : ℕ → ℝ) (L₁ L₂ L₃ : ℝ) :
    ConvergesTo (fun n => x (2 * n)) L₁ → ConvergesTo (fun n => x (2 * n + 1)) L₂ → ConvergesTo (fun n => x (3 * n)) L₃ → ∃ L, ConvergesTo x L := by
  hint (hidden := true) "Try `intro h₁ h₂ h₃`."
  intro h₁ h₂ h₃
  hint (hidden := true) "$(x_{6n})$ is a subsequence of both the even terms and the $(x_{3n})$, so $L_1 = L_3$; $(x_{6n+3})$ is a subsequence of both the odd terms and $(x_{3n})$, so $L_2 = L_3$. Then even and odd terms share a limit."
  hint (hidden := true) "First prove two helpers: limits are unique, and $y_{g(n)} \\to A$ whenever $y_n \\to A$ and $g(n) \\ge n$. For the end, `Nat.even_or_odd' n` writes $n = 2k$ or $2k + 1$."
  hint (hidden := true) "Try `have uniq : ∀ (y : ℕ → ℝ) (A B : ℝ), ConvergesTo y A → ConvergesTo y B → A = B`."
  have uniq : ∀ (y : ℕ → ℝ) (A B : ℝ), ConvergesTo y A → ConvergesTo y B → A = B := by
    intro y A B hA hB
    by_contra hne
    have hε : 0 < |A - B| / 2 := by
      have : 0 < |A - B| := abs_pos.mpr (sub_ne_zero.mpr hne)
      positivity
    obtain ⟨N₁, hN₁⟩ := hA _ hε
    obtain ⟨N₂, hN₂⟩ := hB _ hε
    have e1 := hN₁ (max N₁ N₂) (le_max_left _ _)
    have e2 := hN₂ (max N₁ N₂) (le_max_right _ _)
    have := abs_sub_le A (y (max N₁ N₂)) B
    rw [abs_sub_comm A (y (max N₁ N₂))] at this
    linarith
  have sub : ∀ (y z : ℕ → ℝ) (A : ℝ) (g : ℕ → ℕ), ConvergesTo y A → (∀ n, n ≤ g n) →
      (∀ n, z n = y (g n)) → ConvergesTo z A := by
    intro y z A g hA hg hz ε hε
    obtain ⟨N, hN⟩ := hA ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [hz n]
    exact hN (g n) (le_trans hn (hg n))
  have e13 : L₁ = L₃ := by
    apply uniq (fun n => x (6 * n)) L₁ L₃
    · exact sub _ _ L₁ (fun n => 3 * n) h₁ (by intro n; omega)
        (fun n => by rw [show 2 * (3 * n) = 6 * n by ring])
    · exact sub _ _ L₃ (fun n => 2 * n) h₃ (by intro n; omega)
        (fun n => by rw [show 3 * (2 * n) = 6 * n by ring])
  have e23 : L₂ = L₃ := by
    apply uniq (fun n => x (6 * n + 3)) L₂ L₃
    · exact sub _ _ L₂ (fun n => 3 * n + 1) h₂ (by intro n; omega)
        (fun n => by rw [show 2 * (3 * n + 1) + 1 = 6 * n + 3 by ring])
    · exact sub _ _ L₃ (fun n => 2 * n + 1) h₃ (by intro n; omega)
        (fun n => by rw [show 3 * (2 * n + 1) = 6 * n + 3 by ring])
  refine ⟨L₃, fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := h₁ ε hε
  obtain ⟨N₂, hN₂⟩ := h₂ ε hε
  refine ⟨2 * (N₁ + N₂), fun n hn => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [← e13]
    exact hN₁ k (by omega)
  · rw [← e23]
    exact hN₂ k (by omega)

/-!
# On paper
Recall that limits are unique and that a subsequence of a sequence converging to $A$ also converges to $A$. The sequence $(x_{6n})$ is a subsequence of $(x_{2n})$ (index $3n$) and of $(x_{3n})$ (index $2n$), so $L_1 = L_3$. Likewise $(x_{6n+3})$ is a subsequence of $(x_{2n+1})$ (index $3n+1$) and of $(x_{3n})$ (index $2n+1$), so $L_2 = L_3$. Call this common value $L$. Given $\varepsilon > 0$, choose $N_1, N_2$ with $|x_{2k} - L| < \varepsilon$ for $k \ge N_1$ and $|x_{2k+1} - L| < \varepsilon$ for $k \ge N_2$. If $n \ge 2(N_1 + N_2)$, write $n = 2k$ or $n = 2k+1$; then $k \ge N_1 + N_2$, so $|x_n - L| < \varepsilon$. Hence $x_n \to L$.
-/
