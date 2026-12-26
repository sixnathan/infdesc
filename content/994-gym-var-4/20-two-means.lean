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
id: gym-var-4.two-means
title: "Two means"
family: What a single move does
difficulty: 2
tags: invariants processes rationals
needs: inequalities
goal_form: intro ha₀ hb₀ ha hb n h
---
-/

/-- Start with two positive rational numbers $a_0, b_0$ and replace them again and again by their arithmetic and harmonic mean: $a_{n+1} = \frac{a_n + b_n}{2}$, $b_{n+1} = \frac{2 a_n b_n}{a_n + b_n}$. If the two numbers are ever equal, $a_n = b_n$ for some $n$, then $a_0 b_0$ is the square of a rational number. -/
theorem gym_var_4_two_means (a b : ℕ → ℚ) :
    0 < a 0 → 0 < b 0 → (∀ n, a (n + 1) = (a n + b n) / 2) → (∀ n, b (n + 1) = 2 * a n * b n / (a n + b n)) → ∀ n : ℕ, a n = b n → ∃ r : ℚ, a 0 * b 0 = r ^ 2 := by
  hint (hidden := true) "Try `intro ha₀ hb₀ ha hb n h`."
  intro ha₀ hb₀ ha hb n h
  hint (hidden := true) "Compute a few steps from $(1, 2)$. The sum changes, the difference changes. Does anything stay?"
  hint (hidden := true) "$a_{n+1} b_{n+1} = \\frac{a_n + b_n}{2} · \\frac{2 a_n b_n}{a_n + b_n}$. What must you know about $a_n + b_n$ to cancel it?"
  hint (hidden := true) "Prove by induction, all three together: $a_n > 0$, $b_n > 0$ and $a_n b_n = a_0 b_0$. Then $r = a_n$ works."
  hint (hidden := true) "Try `have inv : ∀ n, 0 < a n ∧ 0 < b n ∧ a n * b n = a 0 * b 0 := by`."
  have inv : ∀ n, 0 < a n ∧ 0 < b n ∧ a n * b n = a 0 * b 0 := by
    intro n
    induction n with
    | zero => exact ⟨ha₀, hb₀, rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hs : 0 < a n + b n := by linarith
      rw [ha, hb]
      refine ⟨by positivity, by positivity, ?_⟩
      rw [← h3]
      field_simp
  use a n
  rw [← (inv n).2.2, ← h]
  ring

/-!
# Conclusion
No game on the surface, and the statement mentions no invariant, but it is the same idea: the pair is a position, the means are the move, the product never changes. New: the invariant needs a companion, $a_n, b_n > 0$, to be provable.

# On paper
Claim: for every $n$, $a_n > 0$, $b_n > 0$ and $a_n b_n = a_0 b_0$. We use induction on $n$. For $n = 0$ this is given. Suppose it holds for $n$. Then $a_n + b_n > 0$, so $a_{n+1}$ and $b_{n+1}$ are well defined and positive, and
$$a_{n+1} b_{n+1} = \frac{a_n + b_n}{2} \cdot \frac{2 a_n b_n}{a_n + b_n} = a_n b_n = a_0 b_0.$$

Now let $a_n = b_n$. Then $a_0 b_0 = a_n b_n = a_n^2$. All the numbers $a_i$ are rational (by induction, sums, products and quotients of rational numbers with non-zero denominators), so $r = a_n$ is a rational number with $a_0 b_0 = r^2$.

For example, starting from $(1, 2)$ the two numbers never meet, because $2$ is not the square of a rational number.
-/
