import GameKit

/-!
---
id: tutorial.intro-many
title: Several assumptions
---

# Intro

Arrows group to the right: `A → B → C` means `A → (B → C)`, which says the same as "if `A` and `B`, then `C`". `intro` accepts several names, one for each statement it assumes.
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

Each name given to `intro` removes one arrow from the goal.

# On paper

Assume $P$ and $Q$. Then $P$.
-/
