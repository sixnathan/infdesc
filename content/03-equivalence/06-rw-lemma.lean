import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: equivalence.rw-lemma
title: Library equivalences
new_theorems: not_or not_not
disabled_tactics: tauto
---

# Intro

Lean's library contains many logical equivalences, and you can `rw` with any of them. Two of
them are now in your inventory:

- `not_or : ¬(p ∨ q) ↔ ¬p ∧ ¬q` (the law you just proved);
- `not_not : ¬¬p ↔ p` (double negation).

The propositions `p`, `q` are filled in automatically when Lean finds the pattern in the goal or
hypothesis.
-/

variable (p q : Prop)

/-- If $\neg(p \vee \neg q)$, then $q \wedge \neg p$. -/
theorem equivalence_rw_lemma (h : ¬(p ∨ ¬q)) : q ∧ ¬p := by
  hint "Simplify `h` with the two library equivalences."
  hint (hidden := true) "Try `rw [not_or, not_not] at h`."
  rw [not_or, not_not] at h
  hint (hidden := true) "Now `obtain ⟨hnp, hq⟩ := h`, and `constructor`."
  obtain ⟨hnp, hq⟩ := h
  constructor
  · exact hq
  · exact hnp

/-!
# Conclusion

The order matters: `not_not` only applies after `not_or` has exposed the `¬¬q`.
-/
