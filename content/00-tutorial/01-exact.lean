import GameKit

/-!
---
id: tutorial.exact
title: Hello, hypothesis
new_tactics: exact
---

# Intro

Above `⊢`: what you have. After it: the goal.

`exact h`: done, if `h` is the goal.
-/


/-- If $P$ holds, then $P$ holds. -/
theorem tutorial_exact (P : Prop) (hp : P) : P := by
  hint "Which line matches the goal?"
  hint (hidden := true) "`hp : P`."
  hint (hidden := true) "Try `exact hp`."
  exact hp

/-!
# Conclusion

Proved. Names are just labels.

# On paper

$P$ holds by hypothesis.
-/
