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
id: gym-var-3.just-enough-room
title: Just enough room
difficulty: 3
tags: pigeonhole counting functions
family: The pigeonhole principle
---
-/

/-- Let $A$ and $B$ be finite sets and $c : B \to \mathbb{N}$ with $|A| \le \sum_{b \in B} c(b)$. Then there is a function $f : A \to B$ such that for every $b \in B$, at most $c(b)$ elements $a \in A$ have $f(a) = b$. -/
theorem var3_just_enough_room {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (c : β → ℕ)
    (h : Fintype.card α ≤ ∑ b, c b) :
    ∃ f : α → β, ∀ b, (Finset.univ.filter (fun a => f a = b)).card ≤ c b := by
  hint (hidden := true) "Think of $A$ as guests and of $B$ as tables with $c(b)$ chairs. What should you assign to a guest first: a table, or something more precise?"
  hint (hidden := true) "Assign chairs. The chairs form a set with $\\sum_b c(b) \\ge |A|$ elements, so the guests can be seated injectively; then forget the chair and remember the table."
  hint (hidden := true) "The set of chairs is `Σ b, Fin (c b)`: pairs `⟨b, i⟩` with `i : Fin (c b)`. `Function.Embedding.nonempty_of_card_le` gives the seating. To bound a fibre, map it injectively into `Finset.range (c b)` (`Finset.card_le_card_of_injOn`); `Sigma.ext` and `Fin.heq_ext_iff` show two chairs are equal."
  hint (hidden := true) "Try `obtain ⟨e⟩ : Nonempty (α ↪ Σ b, Fin (c b)) := Function.Embedding.nonempty_of_card_le (by simp; exact h)`."
  obtain ⟨e⟩ : Nonempty (α ↪ Σ b, Fin (c b)) :=
    Function.Embedding.nonempty_of_card_le (by simp; exact h)
  refine ⟨fun a => (e a).1, fun b => ?_⟩
  have hsub : (Finset.univ.filter (fun a => (e a).1 = b)).card ≤ (Finset.range (c b)).card := by
    apply Finset.card_le_card_of_injOn (fun a => ((e a).2 : ℕ))
    · intro a ha
      have hb : (e a).1 = b := by simp at ha; exact ha
      simp only [Finset.coe_range, Set.mem_Iio]
      rw [← hb]
      exact (e a).2.isLt
    · intro a ha a' ha' heq
      have h1 : (e a).1 = b := by simp at ha; exact ha
      have h2 : (e a').1 = b := by simp at ha'; exact ha'
      apply e.injective
      exact Sigma.ext (h1.trans h2.symm) ((Fin.heq_ext_iff (by rw [h1, h2])).mpr heq)
  rw [Finset.card_range] at hsub
  exact hsub

/-!
# Conclusion
The converse of the previous problem, so its bound cannot be improved: one element fewer, and nothing need overflow. Counting forces a collision there; here an injection, into chairs rather than boxes, avoids one.

# On paper
Let $C = \{(b, i) \mid b \in B,\ 0 \le i < c(b)\}$. For each $b$ there are exactly $c(b)$ pairs in $C$ with first entry $b$, so $|C| = \sum_{b \in B} c(b) \ge |A|$. Hence there is an injection $e : A \to C$.

Let $f(a)$ be the first entry of $e(a)$. Fix $b \in B$ and let $A_b = \{a \in A \mid f(a) = b\}$. For $a \in A_b$ we have $e(a) = (b, i_a)$ with $0 \le i_a < c(b)$. If $a, a' \in A_b$ and $i_a = i_{a'}$, then $e(a) = e(a')$, so $a = a'$. Thus $a \mapsto i_a$ is an injection from $A_b$ to $\{0, \ldots, c(b) - 1\}$, and therefore $|A_b| \le c(b)$.

Together with the previous problem: every $f : A \to B$ overfills some $b$ if and only if $|A| > \sum_b c(b)$.
-/
