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
id: gym-var-1.forgetting-the-time
title: "Forgetting the time"
difficulty: 3
tags: induction inequalities counterexample
family: Strengthening the induction hypothesis
needs: convergence induction
---
# Intro
In *Growing ever more slowly* the numbers $x_{n+1} = x_n(1 + 2^{-(n+1)})$ stayed below $3$. The bound used in that proof mentioned $n$.
-/

/-- There are no property $Q$ of rational numbers and $B \in \mathbb{Q}$ such that: $1$ has $Q$; whenever $x$ has $Q$, so has $x\left(1 + \frac{1}{2^{n+1}}\right)$ for every $n \in \mathbb{N}$; and every $x$ with $Q$ satisfies $x < B$. -/
theorem gym_var1_forgetting_time :
    ¬ ∃ (Q : ℚ → Prop) (B : ℚ), Q 1 ∧ (∀ x (n : ℕ), Q x → Q (x * (1 + 1 / 2 ^ (n + 1)))) ∧
      ∀ x, Q x → x < B := by
  hint (hidden := true) "$Q$ does not know how many steps were made. Which steps will you use, and how often?"
  hint (hidden := true) "Use $n = 0$ every time: $1, \\frac32, \\frac94, \\dots$ all have $Q$. Now you need that these numbers have no upper bound."
  hint (hidden := true) "Show by induction on $k$ that some $x \\geq 1 + k/2$ has $Q$. Then take $k > 2B$ (`exists_nat_gt`)."
  hint (hidden := true) "Try `rintro ⟨Q, B, h1, hstep, hB⟩`, then `have key : ∀ k : ℕ, ∃ x, Q x ∧ 1 + (k : ℚ) / 2 ≤ x`."
  rintro ⟨Q, B, h1, hstep, hB⟩
  have key : ∀ k : ℕ, ∃ x, Q x ∧ 1 + (k : ℚ) / 2 ≤ x := by
    intro k
    induction k with
    | zero =>
      use 1
      constructor
      · exact h1
      · norm_num
    | succ k ih =>
      obtain ⟨x, hx, hle⟩ := ih
      use x * (1 + 1 / 2 ^ (0 + 1))
      constructor
      · exact hstep x 0 hx
      · have hk : (0 : ℚ) ≤ k := by positivity
        push_cast
        norm_num
        linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B)
  obtain ⟨x, hx, hle⟩ := key k
  have hlt := hB x hx
  linarith

/-!
# Conclusion
A strengthening always exists, but not always in the words you would like: here it can't be a statement about the number $x$ alone. The state must include the time $n$, as $x \leq 3(1 - 2^{-n})$ does.

# On paper
Suppose there are such $Q$ and $B$.

*Claim:* for every $k \in \mathbb{N}$ there is $x$ with $Q$ and $x \geq 1 + \frac k2$. For $k = 0$ take $x = 1$. Suppose $x$ has $Q$ and $x \geq 1 + \frac k2$. Using the second condition with $n = 0$, $\frac32 x$ has $Q$, and
$$\tfrac32 x \geq \tfrac32 + \tfrac{3k}{4} \geq \tfrac32 + \tfrac k2 = 1 + \tfrac{k+1}{2}.$$
This proves the claim by induction.

Choose a natural number $k > 2B$. By the claim there is $x$ with $Q$ and $x \geq 1 + \frac k2 > 1 + B > B$. But every $x$ with $Q$ satisfies $x < B$. Contradiction.
-/
