import GameKit

/-!
---
id: tutorial.function
title: Using an if-then
---

# Intro

A proof of `A → B` behaves like a function: given a proof of `A`, it produces a proof of `B`. Lean writes function application with a space, so if `h : A → B` and `ha : A`, then `h ha` is a proof of `B`.
-/


/-- If it rains, and rain makes the street wet, then the street is wet. -/
theorem tutorial_function (Rain Wet : Prop) (hr : Rain) (hrw : Rain → Wet) : Wet := by
  hint "Which one ends in `Wet`?"
  hint (hidden := true) "`hrw` needs `hr`."
  hint (hidden := true) "Try `exact hrw hr`."
  exact hrw hr

/-!
# Conclusion

Using an implication this way is called *modus ponens*.

# On paper

It rains, so the street is wet.
-/
