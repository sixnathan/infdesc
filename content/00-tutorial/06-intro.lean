import GameKit

/-!
---
id: tutorial.intro
title: Assume, then show
new_tactics: intro
---

# Intro

Goal `A → B`? `intro ha`: assume `A`, show `B`.
-/


/-- If $Q$ holds, then $P \Rightarrow Q$ holds, whatever $P$ is. -/
theorem tutorial_intro (P Q : Prop) (hq : Q) : P → Q := by
  hint "An arrow goal: assume first."
  hint (hidden := true) "`intro`."
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "Which one proves `Q`?"
  hint (hidden := true) "Try `exact hq`."
  exact hq

/-!
# Conclusion

`intro`: "suppose that…".

# On paper

Suppose $P$. Then $Q$, by hypothesis.
-/
