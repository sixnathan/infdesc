import GameKit

/-!
---
id: tutorial.apply-two
title: Two things to show
---

# Intro

With `h : A → B → C` and the goal `C`,

```
apply h
```

leaves *two* goals: `A` and `B`. Both are needed before `h` gives `C`.

The panel lists all open goals. Tactics act on the first one; when it is closed, the next one
moves up. The proof is finished only when the last goal is gone. (Lean may label goals `case a`
and so on; you can ignore the labels.)
-/


/-- If $P$, $Q$ and $P \Rightarrow (Q \Rightarrow R)$ hold, then $R$ holds. -/
theorem tutorial_apply_two (P Q R : Prop) (hp : P) (hq : Q) (h : P → Q → R) : R := by
  hint "Which hypothesis ends in `R`? What does it need?"
  hint (hidden := true) "`h` needs a proof of `P` and a proof of `Q`. Applying it leaves both as goals."
  hint (hidden := true) "Try `apply h`."
  apply h
  hint "Two goals are open. The first is `P`."
  hint (hidden := true) "Try `exact hp`."
  exact hp
  hint "One goal left: `Q`."
  hint (hidden := true) "Try `exact hq`."
  exact hq

/-!
# Conclusion

Forwards it is one line: `exact h hp hq`. A function of two inputs takes them one after the
other, with spaces.

# On paper

Since $P \Rightarrow (Q \Rightarrow R)$, to show $R$ it suffices to show $P$ and $Q$. Both hold
by hypothesis.
-/
