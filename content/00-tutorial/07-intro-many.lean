import GameKit

/-!
---
id: tutorial.intro-many
title: Several assumptions
---

# Intro

Arrows group to the right: `A → B → C` means `A → (B → C)`. It reads "if `A`, then if `B`,
then `C`", which is the same as "if `A` and `B`, then `C`".

Proving it takes two assumptions. You can write two `intro`s, or one with two names:

```
intro ha hb
```

gives `ha : A` and `hb : B` above the line, and leaves the goal `C`.
-/


/-- If $P$, then if $Q$, then $P$. -/
theorem tutorial_intro_many (P Q : Prop) : P → Q → P := by
  hint "There are no hypotheses yet. How many assumptions does the goal offer?"
  hint (hidden := true) "`intro` takes one name for each assumption."
  hint (hidden := true) "Try `intro hp hq`."
  intro hp hq
  hint "Which hypothesis is the goal?"
  hint (hidden := true) "Try `exact {hp}`."
  exact hp

/-!
# Conclusion

This time every hypothesis came from the goal itself. `intro` takes as many names as there are
arrows to strip.

# On paper

Assume $P$, and assume $Q$. Then $P$ holds by the first assumption. Hence
$P \Rightarrow (Q \Rightarrow P)$.
-/
