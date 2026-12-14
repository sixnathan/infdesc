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

**Definition.** An *event* is a set $A \subseteq \Omega$ of equally likely outcomes, and
$\mathbb{P}[A] = |A| / |\Omega|$. In Lean, events are `Finset Ω`, `Fintype.card Ω` is
$|\Omega|$, and

```
def prob (A : Finset Ω) : ℚ := A.card / Fintype.card Ω
```

The *sure event* $\Omega$ is `Finset.univ`. `[Nonempty Ω]` is what makes
`Fintype.card_ne_zero` true.
-/

/-- The uniform probability of an event `A` in a finite sample space `Ω`: the fraction of
outcomes that lie in `A`. -/
def prob {Ω : Type} [Fintype Ω] (A : Finset Ω) : ℚ := A.card / Fintype.card Ω

/-- The sure event has probability $1$: $\mathbb{P}[\Omega] = 1$. -/
theorem probability_sure_event {Ω : Type} [Fintype Ω] [Nonempty Ω] : prob (Finset.univ : Finset Ω) = 1 := by
  hint "`prob` is a definition. Look inside it."
  hint (hidden := true) "Try `unfold prob`."
  unfold prob
  hint "How many outcomes does `Finset.univ` have?"
  hint (hidden := true) "Try `rw [Finset.card_univ]`."
  rw [Finset.card_univ]
  hint "The goal is `a / a = 1`. When is that true?"
  hint (hidden := true) "Try `apply div_self`."
  apply div_self
  hint "This is `Fintype.card_ne_zero`, up to a cast to `ℚ`."
  hint (hidden := true) "Try `exact_mod_cast Fintype.card_ne_zero`."
  exact_mod_cast Fintype.card_ne_zero

/-!
# Conclusion

From now on each result joins your inventory as a lemma. This one is `prob_univ`.

# On paper
Every outcome lies in $\Omega$, so $\mathbb{P}[\Omega] = |\Omega| / |\Omega|$. Since $\Omega$ is nonempty, $|\Omega| \ne 0$, and so this fraction equals $1$.
-/
