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
id: equivalence.boss
title: "The drinker paradox"
disabled_tactics: tauto
---

# Intro

In any non-empty pub there is a person such that, if that person is drinking, then everyone in
the pub is drinking. It sounds absurd, but it is a theorem of logic.

Here `α` is the set of people in the pub, `a` is one of them, and `P x` means “`x` is drinking”.
-/

variable (α : Type) (P : α → Prop)

/-- In a non-empty pub, there is someone such that if they drink, then everybody drinks. -/
theorem equivalence_drinker_paradox (a : α) : ∃ x, P x → ∀ y, P y := by
  hint "There is no obvious witness. What could you split into cases?"
  hint (hidden := true) "Either everyone drinks, or not everyone does."
  hint (hidden := true) "Try `by_cases h : ∀ y, P y`."
  by_cases h : ∀ y, P y
  · hint "If everyone drinks, who could be the witness?"
    hint (hidden := true) "Anyone works, and you know one person."
    hint (hidden := true) "Try `use a`, then `intro ha` and `exact h`."
    use a
    intro ha
    exact h
  · hint "What does `h` say in this case? Can you make it concrete?"
    hint (hidden := true) "Someone is not drinking. Push the negation, then name them."
    hint (hidden := true) "Try `push Not at h`, then `obtain ⟨b, hb⟩ := h`."
    push Not at h
    obtain ⟨b, hb⟩ := h
    hint "Who should be the witness now?"
    hint (hidden := true) "The non-drinker: the implication's hypothesis is then false."
    hint (hidden := true) "Try `use b`, then `intro hb'` and `contradiction`."
    use b
    intro hb'
    contradiction

/-!
# Conclusion

The paradox dissolves once the witness is a non-drinker: “if they drink, everyone drinks” is
then true for free. This completes Chapter 1.

# On paper

Let $a$ be the given person. By the law of excluded middle, either everyone drinks or not.

If $P(y)$ holds for every $y$, take $x = a$. The implication $P(a) \Rightarrow \forall y, P(y)$ holds because its conclusion is true.

Otherwise, negating, there is some $b$ with $\neg P(b)$. Take $x = b$. If $P(b)$, this contradicts $\neg P(b)$, so anything follows, in particular $\forall y, P(y)$. So the implication holds for $b$.

In both cases a suitable $x$ exists. The non-emptiness of the pub was needed in the first case.
-/
