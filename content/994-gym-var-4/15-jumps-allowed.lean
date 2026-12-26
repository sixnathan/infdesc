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
id: gym-var-4.jumps-allowed
title: "Jumps allowed"
family: The largest point that moves up
difficulty: 3
tags: suprema fixed-points monotone reals
needs: orders numbers
goal_form: intro hlub f hmaps hmono
---

# Intro

`f` may jump, so the intermediate value theorem is no help. The hypothesis `hlub` is the completeness of ℝ: every inhabited set of reals with an upper bound has a least upper bound.
-/

/-- Let $f : \mathbb{R} \to \mathbb{R}$ map the interval $[0, 1]$ into itself, and let $f$ be monotone on $[0, 1]$: $f(x) \le f(y)$ for $0 \le x \le y \le 1$. Then $f(p) = p$ for some $p \in [0, 1]$, although $f$ need not be continuous. -/
theorem gym_var_4_jumps_allowed :
    (∀ S : Set ℝ, (∃ x, x ∈ S) → (∃ b, ∀ x ∈ S, x ≤ b) →
      ∃ p, (∀ x ∈ S, x ≤ p) ∧ ∀ b, (∀ x ∈ S, x ≤ b) → p ≤ b) → ∀ (f : ℝ → ℝ), (∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x ∧ f x ≤ 1) → (∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → f x ≤ f y) → ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ f p = p := by
  hint (hidden := true) "Try `intro hlub f hmaps hmono`."
  intro hlub f hmaps hmono
  hint (hidden := true) "Which points of the graph lie on or above the diagonal? Is there a last one?"
  hint (hidden := true) "Let $S$ be the set of $x ∈ [0, 1]$ with $x ≤ f(x)$, and $p$ its least upper bound. Prove $p ≤ f(p)$ first."
  hint (hidden := true) "For $x ∈ S$: $x ≤ f(x) ≤ f(p)$, so $f(p)$ is an upper bound of $S$ and $p ≤ f(p)$. Then $f(p) ≤ f(f(p))$, so $f(p) ∈ S$ and $f(p) ≤ p$."
  hint (hidden := true) "Try `have h0 : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ x ≤ f x}`, then `obtain ⟨p, hup, hleast⟩ := hlub {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ x ≤ f x} ⟨0, h0⟩ ⟨1, fun x hx => hx.2.1⟩`."
  have h0 : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ x ≤ f x} := by
    have := hmaps 0 (by norm_num) (by norm_num)
    exact ⟨by norm_num, by norm_num, this.1⟩
  obtain ⟨p, hup, hleast⟩ := hlub {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ x ≤ f x} ⟨0, h0⟩ ⟨1, fun x hx => hx.2.1⟩
  have hp0 : 0 ≤ p := hup 0 h0
  have hp1 : p ≤ 1 := hleast 1 (fun x hx => hx.2.1)
  have h1 : p ≤ f p := by
    apply hleast
    intro x hx
    have := hmono x p hx.1 (hup x hx) hp1
    linarith [hx.2.2]
  have hfp := hmaps p hp0 hp1
  have h2 : f p ≤ p := hup (f p) ⟨hfp.1, hfp.2, hmono p (f p) hp0 h1 hfp.2⟩
  use p
  constructor
  · exact hp0
  · constructor
    · exact hp1
    · linarith

/-!
# Conclusion
Back to numbers, but now neither "least element" nor "union" is available. The set $\{x \le f(x)\}$ may have no last element *a priori*; its supremum exists, and the new step is to show that the supremum itself satisfies $p \le f(p)$.

# On paper
Let $S = \{x \in [0,1] : x \le f(x)\}$. Since $f(0) \ge 0$, $0 \in S$; and $1$ is an upper bound. So $p = \sup S$ exists and $0 \le p \le 1$.

*$p \le f(p)$.* Let $x \in S$. Then $x \le p$, both in $[0,1]$, so $x \le f(x) \le f(p)$. Hence $f(p)$ is an upper bound of $S$, and $p$, the least one, satisfies $p \le f(p)$.

*$f(p) \le p$.* Both $p$ and $f(p)$ lie in $[0,1]$ and $p \le f(p)$, so monotonicity gives $f(p) \le f(f(p))$. Therefore $f(p) \in S$, and so $f(p) \le p$.

Hence $f(p) = p$ with $p \in [0,1]$.
-/
