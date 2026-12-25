import GameKit

/-!
---
id: tutorial.intro
title: Assume, then show
new_tactics: intro
---

# Intro

To prove `A → B`, one assumes `A` and proves `B`. The tactic `intro h` does this: it adds `h : A` to the hypotheses and leaves `B` as the goal.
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

`intro` is the "suppose that" of a written proof.

# On paper

Suppose $P$. Then $Q$, by hypothesis.
-/
