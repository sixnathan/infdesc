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
id: probability.sure-event
title: The sure event
new_theorems: Finset.card_univ div_self Fintype.card_ne_zero
new_definitions: prob
disabled_tactics: simp norm_num field_simp
---

# Intro

A **probability space** in the book's Chapter 11 is a set $\Omega$ of outcomes together with a
probability for each outcome. We stay with the friendliest case: $\Omega$ is finite and every
outcome is equally likely. An **event** is a subset $A \subseteq \Omega$, and its probability is
the fraction of outcomes in it:
$$\mathbb{P}[A] = \frac{|A|}{|\Omega|}.$$

In Lean, `Ω` is a type with a `Fintype` instance (so it is finite), events are `Finset Ω`, and
`Fintype.card Ω` is $|\Omega|$. The definition at the top of this level reads

    def prob (A : Finset Ω) : ℚ := A.card / Fintype.card Ω

so probabilities are rational numbers. We also assume `[Nonempty Ω]`: there is at least one
outcome.

The **sure event** is all of $\Omega$, written `Finset.univ`. Show that it has probability 1.

Tools:

* `unfold prob` replaces `prob` by its definition;
* `Finset.card_univ : Finset.univ.card = Fintype.card Ω`;
* `div_self : a ≠ 0 → a / a = 1`;
* `Fintype.card_ne_zero : Fintype.card Ω ≠ 0` (this is where `Nonempty Ω` is used).
-/

/-- The uniform probability of an event `A` in a finite sample space `Ω`: the fraction of
outcomes that lie in `A`. -/
def prob {Ω : Type} [Fintype Ω] (A : Finset Ω) : ℚ := A.card / Fintype.card Ω

/-- The sure event has probability $1$: $\mathbb{P}[\Omega] = 1$. -/
theorem probability_sure_event {Ω : Type} [Fintype Ω] [Nonempty Ω] : prob (Finset.univ : Finset Ω) = 1 := by
  hint "`prob` is a definition. Look inside it."
  hint (hidden := true) "`unfold prob`"
  unfold prob
  hint "How many outcomes does `Finset.univ` have?"
  hint (hidden := true) "`rw [Finset.card_univ]`"
  rw [Finset.card_univ]
  hint "The goal has the form `a / a = 1`. When is that true?"
  hint (hidden := true) "`apply div_self` reduces it to `a ≠ 0`."
  apply div_self
  hint "The goal is `(Fintype.card Ω : ℚ) ≠ 0`, which is `Fintype.card_ne_zero` up to a cast."
  hint (hidden := true) "Try `exact_mod_cast Fintype.card_ne_zero`."
  exact_mod_cast Fintype.card_ne_zero

/-!
# Conclusion

Every outcome lies in $\Omega$, so the fraction is $|\Omega| / |\Omega| = 1$. From now on the
results you prove become lemmas in your inventory: this one is called `prob_univ`.
-/
