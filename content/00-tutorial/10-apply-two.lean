import GameKit

/-!
---
id: tutorial.apply-two
title: Two things to show
goal_form: intro hp hq h
---

# Intro

If `h : A → B → C`, then `apply h` turns the goal `C` into two goals, `A` and `B`. Tactics act on the first goal, and the proof is complete when every goal is closed.
-/


/-- If $P$, $Q$ and $P \Rightarrow (Q \Rightarrow R)$ hold, then $R$ holds. -/
theorem tutorial_apply_two (P Q R : Prop) :
    P → Q → (P → Q → R) → R := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp hq h`."
  intro hp hq h
  hint "Which one ends in `R`?"
  hint (hidden := true) "`h`: leaves `P` and `Q`."
  hint (hidden := true) "Try `apply h`."
  apply h
  hint "First `P`."
  hint (hidden := true) "Try `exact hp`."
  exact hp
  hint "Then `Q`."
  hint (hidden := true) "Try `exact hq`."
  exact hq

/-!
# Conclusion

A function of two inputs takes them in order, separated by spaces: `h ha hb`.

# On paper

$P$ and $Q$ suffice; both hold.
-/
