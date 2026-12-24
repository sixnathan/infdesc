import GameKit

/-!
---
id: tutorial.intro-many
title: Several assumptions
---

# Intro

`A → B → C`: two assumptions. `intro ha hb`.
-/


/-- If $P$, then if $Q$, then $P$. -/
theorem tutorial_intro_many (P Q : Prop) : P → Q → P := by
  hint "How many arrows?"
  hint (hidden := true) "One name per arrow."
  hint (hidden := true) "Try `intro hp hq`."
  intro hp hq
  hint "Which one is the goal?"
  hint (hidden := true) "Try `exact {hp}`."
  exact hp

/-!
# Conclusion

One name per arrow.

# On paper

Assume $P$ and $Q$. Then $P$.
-/
