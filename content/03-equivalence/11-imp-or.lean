import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: equivalence.imp-or
title: Implication as disjunction
disabled_tactics: tauto push
---

# Intro

An implication `p → q` is false only when `p` is true and `q` is false. So it is equivalent to
`¬p ∨ q`: "either `p` fails, or `q` holds". This equivalence is how the book shows that the
truth table of `→` is forced on us.

Prove it by hand. One direction needs the law of excluded middle.
-/

variable (p q : Prop)

/-- $p \Rightarrow q$ is logically equivalent to $\neg p \vee q$. -/
theorem equivalence_imp_or : (p → q) ↔ (¬p ∨ q) := by
  hint "Split into the two directions."
  constructor
  · hint "Assume `p → q`. Whether you go left or right depends on `p`."
    hint (hidden := true) "Try `intro h`, then `by_cases hp : p`."
    intro h
    by_cases hp : p
    · right
      exact h hp
    · left
      exact hp
  · hint "Assume `¬p ∨ q` (splitting into cases) and assume `p`."
    hint (hidden := true) "Try `rintro (hnp | hq) hp`."
    rintro (hnp | hq) hp
    · hint "Here `hnp` and `hp` clash."
      hint (hidden := true) "Try `contradiction`."
      contradiction
    · exact hq

/-!
# Conclusion

This equivalence is in the library under the name `imp_iff_not_or`.
-/
