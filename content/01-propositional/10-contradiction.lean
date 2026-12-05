import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: propositional.contradiction
title: Spotting a contradiction
new_tactics: contradiction
---

# Intro

**Strategy (assuming a negation).** If you know both `p` and `¬p`, you have a contradiction,
and the proof is finished.

The `contradiction` tactic looks through your hypotheses for an obvious clash, such as some
`hp : p` next to `hnp : ¬p` (or a hypothesis `False`), and closes the goal if it finds one,
whatever the goal is.
-/

/-- From $p \wedge \neg p$, any $q$ follows. -/
theorem propositional_contradiction (p q : Prop) (h : p ∧ ¬p) : q := by
  hint "The clash is hidden inside `h`. Take it apart first."
  hint (hidden := true) "Try `obtain ⟨hp, hnp⟩ := h`."
  obtain ⟨hp, hnp⟩ := h
  hint "Now `hp` and `hnp` contradict each other."
  hint (hidden := true) "Try `contradiction`."
  contradiction

/-!
# Conclusion

`contradiction` only finds clashes that are already sitting in the hypotheses. If you first
need to do some work to reach `False`, use `exfalso` (or `apply` a negation) instead.
-/
