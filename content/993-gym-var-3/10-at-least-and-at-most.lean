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
id: gym-var-3.at-least-and-at-most
title: At least r, at most s
difficulty: 3
tags: double-counting
family: Counting in two ways
needs: counting series
goal_form: intro hr hs
---
-/

/-- Let $R$ be a relation between finite sets $A$ and $B$, and $r, s \in \mathbb{N}$. Suppose every $a \in A$ is related to at least $r$ elements of $B$, and every $b \in B$ is related to at most $s$ elements of $A$. Then $r|A| \le s|B|$; and if $r|A| = s|B|$, then every $a$ is related to exactly $r$ elements and every $b$ to exactly $s$. -/
theorem var3_at_least_and_at_most {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] (r s : ℕ) :
    (∀ a, r ≤ (Finset.univ.filter (fun b => R a b)).card) → (∀ b, (Finset.univ.filter (fun a => R a b)).card ≤ s) → r * Fintype.card α ≤ s * Fintype.card β ∧
      (r * Fintype.card α = s * Fintype.card β →
        (∀ a, (Finset.univ.filter (fun b => R a b)).card = r) ∧
        (∀ b, (Finset.univ.filter (fun a => R a b)).card = s)) := by
  hint (hidden := true) "Try `intro hr hs`."
  intro hr hs
  hint (hidden := true) "Library facts you may need: `Finset.card_filter p s : (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0`, `Finset.sum_comm : ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y` and `Finset.sum_lt_sum : (∀ i ∈ s, f i ≤ g i) → (∃ i ∈ s, f i < g i) → ∑ i ∈ s, f i < ∑ i ∈ s, g i`."
  hint (hidden := true) "Which set has a size lying between $r|A|$ and $s|B|$?"
  hint (hidden := true) "The set of related pairs. If a chain $x \\le N \\le y$ has $x = y$, then nothing in it was lost: what if a single $a$ had more than $r$ partners?"
  hint (hidden := true) "Count the pairs both ways with `Finset.card_filter` and `Finset.sum_comm`, then bound with `Finset.sum_le_sum`. For the second part use `Finset.sum_lt_sum`."
  hint (hidden := true) "Try `have hswap : ∑ a, (Finset.univ.filter (fun b => R a b)).card = ∑ b, (Finset.univ.filter (fun a => R a b)).card`."
  have hswap : ∑ a, (Finset.univ.filter (fun b => R a b)).card
      = ∑ b, (Finset.univ.filter (fun a => R a b)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : ∑ _a : α, r = r * Fintype.card α := by simp [mul_comm]
  have h2 : ∑ _b : β, s = s * Fintype.card β := by simp [mul_comm]
  have h3 := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hr a)
  have h4 := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hs b)
  refine ⟨by omega, fun heq => ⟨?_, ?_⟩⟩
  · intro a
    by_contra hne
    have := Finset.sum_lt_sum (fun a (_ : a ∈ Finset.univ) => hr a)
      ⟨a, Finset.mem_univ a, lt_of_le_of_ne (hr a) (Ne.symm hne)⟩
    omega
  · intro b
    by_contra hne
    have := Finset.sum_lt_sum (fun b (_ : b ∈ Finset.univ) => hs b)
      ⟨b, Finset.mem_univ b, lt_of_le_of_ne (hs b) hne⟩
    omega

/-!
# Conclusion
Numbers have become parameters and equalities have become bounds. The seven students are the case $|A| = 7$, $r = 3$, $|B| = 5$, $s = 4$, where $21 \le 20$ fails. The case of equality comes from the same count.

# On paper
Let $N$ be the number of pairs $(a, b)$ with $a \mathrel{R} b$. Write $d(a)$ for the number of $b$ related to $a$, and $e(b)$ for the number of $a$ related to $b$. Counting the pairs by their first and by their second entry,
$$\sum_{a \in A} d(a) = N = \sum_{b \in B} e(b).$$
Since $d(a) \ge r$ for all $a$ and $e(b) \le s$ for all $b$, we get $r|A| \le N \le s|B|$, the first claim.

Now let $r|A| = s|B|$. Then $N = r|A| = s|B|$. If some $a_0$ had $d(a_0) \ne r$, then $d(a_0) > r$, while $d(a) \ge r$ for the other $a$, so $N = \sum_a d(a) > r|A|$, a contradiction. Likewise, if some $b_0$ had $e(b_0) \ne s$, then $e(b_0) < s$ and $N = \sum_b e(b) < s|B|$, a contradiction. So $d(a) = r$ and $e(b) = s$ for all $a$ and $b$.
-/
