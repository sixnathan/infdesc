import GameKit

/-!
---
id: tutorial.function
title: Using an if-then
---

# Intro

`h : A → B`: if `A`, then `B`.

`h ha`: give it `ha : A`, get `B`.
-/


/-- If it rains, and rain makes the street wet, then the street is wet. -/
theorem tutorial_function (Rain Wet : Prop) (hr : Rain) (hrw : Rain → Wet) : Wet := by
  hint "Which one ends in `Wet`?"
  hint (hidden := true) "`hrw` needs `hr`."
  hint (hidden := true) "Try `exact hrw hr`."
  exact hrw hr

/-!
# Conclusion

Function first, then input.

# On paper

It rains, so the street is wet.
-/
