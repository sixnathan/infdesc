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
id: gym-var-1.when-may-we-swap
title: "When may we swap?"
difficulty: 3
tags: quantifiers orders general
family: The order of the quantifiers
---
-/

/-- Let $D$ be a nonempty set with a reflexive and transitive relation $\leq$. Call $P \subseteq D$ *permanent* if $P(d)$ and $d \leq e$ imply $P(e)$. The following are equivalent. (1) Any $a, b \in D$ have some $c \in D$ with $a \leq c$ and $b \leq c$. (2) For every $k \in \mathbb{N}$ and all permanent $P_0, P_1, P_2, \dots$: if for every $i < k$ there is a $d$ with $P_i(d)$, then there is one $d$ with $P_i(d)$ for every $i < k$. -/
theorem gym_var1_when_swap {D : Type} [Preorder D] [Nonempty D] :
    (∀ a b : D, ∃ c, a ≤ c ∧ b ≤ c) ↔
      ∀ (k : ℕ) (P : ℕ → D → Prop), (∀ i d e, P i d → d ≤ e → P i e) →
        (∀ i < k, ∃ d, P i d) → ∃ d, ∀ i < k, P i d := by
  hint (hidden := true) "One direction is like finding a common denominator. In the other, you may choose $k$ and the properties. Two elements $a$, $b$ are given: which two properties?"
  hint (hidden := true) "($\\Rightarrow$) Induct on $k$, and where a product was taken before, use $c$. ($\\Leftarrow$) $P_0(d)$: $a \\leq d$. $P_1(d)$: $b \\leq d$."
  hint (hidden := true) "($\\Leftarrow$) One formula for all $i$: `fun i d => (i = 0 → a ≤ d) ∧ (i ≠ 0 → b ≤ d)`, with `k = 2`."
  hint (hidden := true) "Try `constructor`, `intro hdir k P hP`, `induction k with`. A preorder has `le_trans` and `le_refl`."
  constructor
  · intro hdir k P hP
    induction k with
    | zero =>
      intro _
      obtain ⟨d⟩ := ‹Nonempty D›
      use d
      intro i hi
      omega
    | succ k ih =>
      intro h
      obtain ⟨d, hd⟩ := ih (fun i hi => h i (by omega))
      obtain ⟨e, he⟩ := h k (by omega)
      obtain ⟨c, hdc, hec⟩ := hdir d e
      use c
      intro i hi
      by_cases hik : i < k
      · exact hP i d c (hd i hik) hdc
      · have hik' : i = k := by omega
        rw [hik']
        exact hP k e c he hec
  · intro h a b
    have hP : ∀ (i : ℕ) (d e : D), ((i = 0 → a ≤ d) ∧ (i ≠ 0 → b ≤ d)) → d ≤ e →
        ((i = 0 → a ≤ e) ∧ (i ≠ 0 → b ≤ e)) := by
      rintro i d e ⟨h1, h2⟩ hde
      exact ⟨fun hi => le_trans (h1 hi) hde, fun hi => le_trans (h2 hi) hde⟩
    have hex : ∀ i < 2, ∃ d, (i = 0 → a ≤ d) ∧ (i ≠ 0 → b ≤ d) := by
      intro i _
      by_cases hi : i = 0
      · use a
        exact ⟨fun _ => le_refl a, fun hne => absurd hi hne⟩
      · use b
        exact ⟨fun h0 => absurd h0 hi, fun _ => le_refl b⟩
    obtain ⟨c, hc⟩ := h 2 (fun i d => (i = 0 → a ≤ d) ∧ (i ≠ 0 → b ≤ d)) hP hex
    use c
    exact ⟨(hc 0 (by norm_num)).1 rfl, (hc 1 (by norm_num)).2 (by norm_num)⟩

/-!
# Conclusion
Thresholds in $\mathbb{N}$ (combine by maximum) and denominators (combine by product, ordered by divisibility) are both cases of (1). The equivalence says that nothing else is needed: being able to combine *two* bounds is exactly what allows finite swaps.

# On paper
(1) ⇒ (2). Let the $P_i$ be permanent; induct on $k$. For $k = 0$ any $d \in D$ will do, and $D \neq \emptyset$. Suppose the claim holds for $k$, and each of $P_0, \dots, P_k$ holds somewhere. By hypothesis there is $d$ with $P_i(d)$ for all $i < k$, and there is $e$ with $P_k(e)$. By (1) choose $c$ with $d \leq c$ and $e \leq c$. As the $P_i$ are permanent, $P_i(c)$ for all $i < k$ and $P_k(c)$.

(2) ⇒ (1). Let $a, b \in D$. Let $P_0(d)$ mean $a \leq d$, and let $P_i(d)$ mean $b \leq d$ for every $i \geq 1$. These are permanent because $\leq$ is transitive. Both $P_0$ and $P_1$ hold somewhere, at $a$ and at $b$, because $\leq$ is reflexive. By (2) with $k = 2$ there is $c$ with $P_0(c)$ and $P_1(c)$, that is, $a \leq c$ and $b \leq c$.
-/
