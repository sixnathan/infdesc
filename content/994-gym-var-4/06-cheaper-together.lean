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
id: gym-var-4.cheaper-together
title: "Cheaper together"
family: The past fades
difficulty: 3
tags: limits subadditive
needs: convergence inequalities division
goal_form: intro hsub hlow hinf
---

# Intro

`ConvergesTo a L`: for every `ε > 0` there is `N` with $|a_n - L| < ε$ for all `n ≥ N`. Here $a_n$ is the price of $n$ items, and a bundle never costs more than its parts bought separately.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- Let $(a_n)$ be a real sequence with $a_{m+n} \le a_m + a_n$ for all $m, n$. Let $L$ be the infimum of the prices per item $\frac{a_n}{n}$, $n \ge 1$: that is, $L n \le a_n$ for all $n \ge 1$, and for every $\varepsilon > 0$ some $m \ge 1$ has $a_m < (L + \varepsilon) m$. Then $\frac{a_n}{n}$ converges to $L$. -/
theorem gym_var_4_cheaper_together (a : ℕ → ℝ) (L : ℝ) :
    (∀ m n, a (m + n) ≤ a m + a n) → (∀ n ≥ 1, L * n ≤ a n) → (∀ ε > 0, ∃ m ≥ 1, a m < (L + ε) * m) → ConvergesTo (fun n => a n / n) L := by
  hint (hidden := true) "Try `intro hsub hlow hinf`."
  intro hsub hlow hinf
  hint (hidden := true) "One bundle size $m$ has a good price per item. How can you use it to buy a huge number $n$ of items?"
  hint (hidden := true) "Divide: $n = mq + r$ with $r < m$. Buy $q$ good bundles and $r$ extra items. The extra costs at most a constant, whatever $n$ is."
  hint (hidden := true) "Show `∀ q r : ℕ, a (m * q + r) ≤ q * a m + a r` by induction on `q`, and bound $a_0, …, a_{m-1}$ by some $C$. Then $a_n ≤ n(L + ε/2) + C + m|L + ε/2|$."
  hint (hidden := true) "Try `intro ε hε`, then `obtain ⟨m, hm, hma⟩ := hinf (ε / 2) (by positivity)`."
  intro ε hε
  obtain ⟨m, hm, hma⟩ := hinf (ε / 2) (by positivity)
  have bundles : ∀ q r : ℕ, a (m * q + r) ≤ q * a m + a r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 := hsub m (m * q + r)
      rw [show m * (q + 1) + r = m + (m * q + r) by ring]
      push_cast
      linarith
  have bound : ∀ k : ℕ, ∃ C : ℝ, ∀ i < k, a i ≤ C := by
    intro k
    induction k with
    | zero => exact ⟨0, fun i hi => absurd hi (by omega)⟩
    | succ k ih =>
      obtain ⟨C, hC⟩ := ih
      use max C (a k)
      intro i hi
      by_cases hik : i = k
      · rw [hik]
        exact le_max_right _ _
      · exact le_trans (hC i (by omega)) (le_max_left _ _)
  obtain ⟨C, hC⟩ := bound m
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + m * |L + ε / 2|) / (ε / 2))
  use N + 1
  intro n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlarge : C + m * |L + ε / 2| < n * (ε / 2) := by
    refine (div_lt_iff₀ (by positivity)).mp (lt_trans hN ?_)
    exact_mod_cast (by omega : N < n)
  have hr : n % m < m := Nat.mod_lt _ hm
  have h1 := bundles (n / m) (n % m)
  rw [Nat.div_add_mod] at h1
  have h2 := hC _ hr
  have h3 : (n : ℝ) = m * (n / m : ℕ) + (n % m : ℕ) := by exact_mod_cast (Nat.div_add_mod n m).symm
  have h4 : ((n / m : ℕ) : ℝ) * a m ≤ (n / m : ℕ) * ((L + ε / 2) * m) :=
    mul_le_mul_of_nonneg_left (le_of_lt hma) (by positivity)
  have h5 : -((n % m : ℕ) * (L + ε / 2)) ≤ m * |L + ε / 2| := by
    have h6 : ((n % m : ℕ) : ℝ) ≤ m := by exact_mod_cast le_of_lt hr
    have h7 : (0 : ℝ) ≤ (n % m : ℕ) := by positivity
    have h8 := neg_abs_le (L + ε / 2)
    have h9 := abs_nonneg (L + ε / 2)
    nlinarith
  have h10 : (L + ε / 2) * n = (n / m : ℕ) * ((L + ε / 2) * m) + (n % m : ℕ) * (L + ε / 2) := by
    rw [h3]
    ring
  have hup : a n < (L + ε) * n := by linarith
  have hdown := hlow n (by omega)
  have hlt : a n / n < L + ε := (div_lt_iff₀ hpos).mpr hup
  have hge : L ≤ a n / n := (le_div_iff₀ hpos).mpr hdown
  rw [abs_lt]
  constructor <;> linarith

/-!
# Conclusion
Synthesis of division with remainder and the fading past. The remainder $r$ plays the role of the early terms: finitely many possible values, so a bounded cost, and dividing by $n$ makes it fade. This is Fekete's lemma.

# On paper
Let $\varepsilon > 0$ and $c = L + \varepsilon/2$. Choose $m \ge 1$ with $a_m < cm$, and let $C$ be an upper bound of the finitely many numbers $a_0, \dots, a_{m-1}$.

By induction on $q$, $a_{mq + r} \le q a_m + a_r$: for $q = 0$ this is an equality, and $a_{m(q+1)+r} \le a_m + a_{mq+r}$.

Let $n \ge 1$ and write $n = mq + r$ with $0 \le r < m$. Then
$$a_n \le q a_m + a_r \le qmc + C = cn - rc + C \le cn + m|c| + C.$$
Choose $N$ with $N\varepsilon/2 > C + m|c|$. For $n > N$ this gives
$$a_n < \left(L + \frac{\varepsilon}{2}\right)n + \frac{\varepsilon}{2} n = (L + \varepsilon) n.$$
Also $a_n \ge Ln$ by assumption. Dividing by $n > 0$, $L \le \frac{a_n}{n} < L + \varepsilon$, so $\left|\frac{a_n}{n} - L\right| < \varepsilon$ for all $n > N$.
-/
