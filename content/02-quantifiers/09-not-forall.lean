import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: quantifiers.not-forall
title: Counterexamples
disabled_tactics: tauto
---

# Intro

**Strategy (proof by counterexample).** To show that `∀ x, P x` is false, it is enough to
find one `x` for which `P x` fails.
-/

variable (α : Type) (P : α → Prop)

/-- If some $x$ satisfies $\neg P(x)$, then it is not the case that $P(x)$ for all $x$. -/
theorem quantifiers_not_forall (h : ∃ x, ¬ P x) : ¬ ∀ x, P x := by
  hint "The goal is a negation. Assume `∀ x, P x` and aim for `False`."
  hint (hidden := true) "Try `intro hall`."
  intro hall
  hint (hidden := true) "Try `obtain ⟨x, hx⟩ := h`."
  obtain ⟨x, hx⟩ := h
  hint "Now `hall x : P x` and `hx : ¬ P x`."
  hint (hidden := true) "Try `exact hx (hall x)`."
  exact hx (hall x)

/-!
# Conclusion

The converse, from `¬ ∀ x, P x` to `∃ x, ¬ P x`, is also true but needs proof by
contradiction. That is the boss of this world.
-/
