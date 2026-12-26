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
id: gym-logic.not-exists-and
title: Negating an existential
difficulty: 1
tags: logic quantifiers
disabled_tactics: simp norm_num
needs: quantifiers
---
-/

/-- No $x$ satisfies both $P(x)$ and $Q(x)$ if and only if every $x$ with $P(x)$ fails $Q(x)$. -/
theorem gym_not_exists_and {X : Type} (P Q : X → Prop) :
    (¬ ∃ x, P x ∧ Q x) ↔ ∀ x, P x → ¬ Q x := by
  hint (hidden := true) "Prove the two directions separately; each one is a chain of assumptions ending in a contradiction."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h x hp hq
    exact h ⟨x, hp, hq⟩
  · rintro h ⟨x, hp, hq⟩
    exact h x hp hq

/-!
# On paper
($\Rightarrow$) Suppose no $x$ has $P(x) \land Q(x)$, and let $x$ satisfy $P(x)$. If $Q(x)$ held, $x$
would witness $\exists x,\ P(x) \land Q(x)$, a contradiction; so $\neg Q(x)$.

($\Leftarrow$) Suppose every $x$ with $P(x)$ fails $Q(x)$, and suppose some $x$ had $P(x)$ and
$Q(x)$. Then $\neg Q(x)$ and $Q(x)$, a contradiction. So no such $x$ exists.
-/
