import GameKit

/-!
---
id: tutorial.goals
title: Pick the right one
---

# Intro

Each hypothesis has a name before the colon and a statement after it. A proof need not use every hypothesis.
-/


/-- If it is sunny, it is warm and it is windy, then it is warm. -/
theorem tutorial_goals (Sunny Warm Windy : Prop) (hs : Sunny) (hw : Warm) (hwi : Windy) :
    Warm := by
  hint "Which one matches?"
  hint (hidden := true) "`hw : Warm`."
  hint (hidden := true) "Try `exact hw`."
  exact hw

/-!
# Conclusion

Names are only labels; Lean accepts any name.

# On paper

It is warm, by hypothesis.
-/
