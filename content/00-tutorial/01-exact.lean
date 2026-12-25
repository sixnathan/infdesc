import GameKit

/-!
---
id: tutorial.exact
title: Hello, hypothesis
new_tactics: exact
---

# Intro

Lines above `⊢` are *hypotheses*, and the statement next to `⊢` is the *goal*. The tactic `exact h` proves the goal with the hypothesis `h`, when `h` is a proof of the goal.
-/


/-- If $P$ holds, then $P$ holds. -/
theorem tutorial_exact (P : Prop) (hp : P) : P := by
  hint "Which line matches the goal?"
  hint (hidden := true) "`hp : P`."
  hint (hidden := true) "Try `exact hp`."
  exact hp

/-!
# Conclusion

A proof is complete when no goals remain.

# On paper

$P$ holds by hypothesis.
-/
