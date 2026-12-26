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
id: gym-var-4.one-point-for-all
title: "One point for all"
family: The largest point that moves up
difficulty: 3
tags: orders fixed-points suprema monotone commuting
needs: orders
goal_form: intro hsup f hf hcomm
---

# Intro

The hypothesis `hsup` gives every subset `S` a least upper bound `a`: an upper bound of `S` with `a ≤ b` for every upper bound `b` of `S`. The index type `ι` may be infinite, and the functions need not have anything in common except that they commute.
-/

/-- Let $(P, \le)$ be a partially ordered set in which every subset has a least upper bound, and let $(f_i)_{i \in I}$ be monotone functions $P \to P$ that commute with each other: $f_i(f_j(x)) = f_j(f_i(x))$. Then they have a common fixed point, and even a greatest one: some $p$ with $f_i(p) = p$ for all $i$, such that $q \le p$ whenever $f_i(q) = q$ for all $i$. -/
theorem gym_var_4_one_point_for_all {P ι : Type} [PartialOrder P] :
    (∀ S : Set P, ∃ a, (∀ x ∈ S, x ≤ a) ∧ ∀ b, (∀ x ∈ S, x ≤ b) → a ≤ b) → ∀ (f : ι → P → P), (∀ i x y, x ≤ y → f i x ≤ f i y) → (∀ i j x, f i (f j x) = f j (f i x)) → ∃ p, (∀ i, f i p = p) ∧ ∀ q, (∀ i, f i q = q) → q ≤ p := by
  hint (hidden := true) "Try `intro hsup f hf hcomm`."
  intro hsup f hf hcomm
  hint (hidden := true) "Each $f_i$ has a greatest fixed point, but these may differ. Build one point that takes all the functions into account from the start."
  hint (hidden := true) "Let $p$ be the least upper bound of $\\{x : x ≤ f_i(x) \\text{ for all } i\\}$. Getting $p ≤ f_i(p)$ is as before. Where do you need the functions to commute?"
  hint (hidden := true) "To get $f_j(p) ≤ p$, show that $f_j(p)$ is in the set: $f_j(p) ≤ f_j(f_i(p)) = f_i(f_j(p))$ for every $i$."
  hint (hidden := true) "Try `obtain ⟨p, hup, hleast⟩ := hsup {x | ∀ i, x ≤ f i x}`."
  obtain ⟨p, hup, hleast⟩ := hsup {x | ∀ i, x ≤ f i x}
  have h1 : ∀ i, p ≤ f i p := by
    intro i
    apply hleast
    intro x hx
    exact le_trans (hx i) (hf i x p (hup x hx))
  have h2 : ∀ j, f j p ≤ p := by
    intro j
    apply hup
    intro i
    rw [hcomm i j p]
    exact hf j p (f i p) (h1 i)
  refine ⟨p, fun i => le_antisymm (h2 i) (h1 i), fun q hq => hup q ?_⟩
  intro i
  rw [hq i]

/-!
# Conclusion
Synthesis: the extreme point of before, for all functions at once, plus commutation. Applying a single $f_j$ must not destroy $x \le f_i(x)$ for the other $i$, and commuting is exactly what guarantees this.

# On paper
Let $Q = \{x \in P : x \le f_i(x) \text{ for all } i \in I\}$ and let $p$ be its least upper bound.

*$p \le f_i(p)$ for every $i$.* For $x \in Q$ we have $x \le p$, so $x \le f_i(x) \le f_i(p)$. So $f_i(p)$ is an upper bound of $Q$, and $p \le f_i(p)$.

*$f_j(p) \le p$ for every $j$.* We show $f_j(p) \in Q$. Let $i \in I$. Apply the monotone $f_j$ to $p \le f_i(p)$ and use that the functions commute:
$$f_j(p) \le f_j(f_i(p)) = f_i(f_j(p)).$$
As $i$ was arbitrary, $f_j(p) \in Q$, hence $f_j(p) \le p$.

So $f_i(p) = p$ for all $i$. If $q$ is any common fixed point, then $q \le f_i(q)$ for all $i$, so $q \in Q$ and $q \le p$. Thus $p$ is the greatest common fixed point.
-/
