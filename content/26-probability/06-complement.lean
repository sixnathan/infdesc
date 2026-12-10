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
id: probability.complement
title: The complement rule
new_theorems: prob_union_of_disjoint Finset.card_compl_add_card sub_div
disabled_tactics: simp norm_num field_simp
---

# Intro

The event "$A$ does not happen" is the complement $A^c = \Omega \setminus A$, written `Aᶜ`
(type `\compl` or `\^c`). Since $A^c$ and $A$ together make up $\Omega$,
$$\mathbb{P}[A^c] = 1 - \mathbb{P}[A].$$
This is often the quickest way to compute a probability: "at least one six in four rolls" is
$1 - \mathbb{P}[\text{no six}]$.

New lemmas:

* `Finset.card_compl_add_card A : Aᶜ.card + A.card = Fintype.card Ω`;
* `sub_div : (a - b) / c = a / c - b / c`.

A fact about natural numbers moves into `ℚ` with `exact_mod_cast`: for `h : m + n = k` in `ℕ`,
`have h2 : (m : ℚ) + n = k := by exact_mod_cast h`.
-/

/-- The uniform probability of an event `A` in a finite sample space `Ω`: the fraction of
outcomes that lie in `A`. -/
def prob {Ω : Type} [Fintype Ω] (A : Finset Ω) : ℚ := A.card / Fintype.card Ω

/-- Proved in an earlier level. -/
lemma prob_univ {Ω : Type} [Fintype Ω] [Nonempty Ω] : prob (Finset.univ : Finset Ω) = 1 := by
  unfold prob
  rw [Finset.card_univ]
  apply div_self
  exact_mod_cast Fintype.card_ne_zero

/-- Proved in an earlier level. -/
lemma prob_empty {Ω : Type} [Fintype Ω] : prob (∅ : Finset Ω) = 0 := by
  unfold prob
  rw [Finset.card_empty]
  push_cast
  rw [zero_div]

/-- Proved in an earlier level. -/
lemma prob_nonneg {Ω : Type} [Fintype Ω] (A : Finset Ω) : 0 ≤ prob A := by
  unfold prob
  positivity

/-- Proved in an earlier level. -/
lemma prob_le_one {Ω : Type} [Fintype Ω] (A : Finset Ω) : prob A ≤ 1 := by
  unfold prob
  apply div_le_one_of_le₀
  · exact_mod_cast Finset.card_le_univ A
  · positivity

/-- Proved in an earlier level. -/
lemma prob_union_of_disjoint {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) (h : Disjoint A B) :
    prob (A ∪ B) = prob A + prob B := by
  unfold prob
  rw [Finset.card_union_of_disjoint h]
  push_cast
  rw [add_div]

/-- For every event $A$, $\mathbb{P}[A^c] = 1 - \mathbb{P}[A]$. -/
theorem probability_complement {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (A : Finset Ω) : prob Aᶜ = 1 - prob A := by
  hint "Work with sizes first: how are `Aᶜ.card` and `A.card` related?"
  hint (hidden := true) "`have h := Finset.card_compl_add_card A`"
  have h := Finset.card_compl_add_card A
  hint "Solve `{h}` for `Aᶜ.card`, in `ℚ` (where subtraction behaves)."
  hint (hidden := true) "Try `have h' : (Aᶜ.card : ℚ) = Fintype.card Ω - A.card := by` and on the
  next lines `have h2 : (Aᶜ.card : ℚ) + A.card = Fintype.card Ω := by exact_mod_cast {h}` and
  `linarith`."
  have h' : (Aᶜ.card : ℚ) = Fintype.card Ω - A.card := by
    have h2 : (Aᶜ.card : ℚ) + A.card = Fintype.card Ω := by exact_mod_cast h
    linarith
  hint "Now look inside `prob` and use `{h'}`. Then split the fraction and simplify `a / a`."
  hint (hidden := true) "`unfold prob` and `rw [{h'}, sub_div, div_self]`."
  unfold prob
  rw [h', sub_div, div_self]
  hint "Only the side condition of `div_self` is left."
  hint (hidden := true) "As in the first level: `exact_mod_cast Fintype.card_ne_zero`."
  exact_mod_cast Fintype.card_ne_zero

/-!
# Conclusion

Rewriting with `div_self` left its hypothesis `a ≠ 0` as a new goal at the end. `rw` does
this whenever a lemma has hypotheses it can't fill in.
-/
