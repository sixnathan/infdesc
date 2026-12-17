import GameKit

/-!
---
id: tutorial.apply
title: Working backwards
new_tactics: apply
---

# Intro

`exact` works forwards: you assemble a proof from what you have. `apply` works backwards, from
the goal. With `h : A → B` and the goal `B`,

```
apply h
```

changes the goal to `A`: to show `B`, it is enough to show `A`.

Working backwards is often easier: you only need to ask which hypothesis *ends* in the goal.
-/


/-- If $P$ and $P \Rightarrow Q$ hold, then $Q$ holds. -/
theorem tutorial_apply (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  hint "Which hypothesis has the goal `Q` as its conclusion?"
  hint (hidden := true) "`hpq` ends in `Q`. Applying it leaves `P` to prove."
  hint (hidden := true) "Try `apply hpq`."
  apply hpq
  hint "The goal is now `P`. What proves it?"
  hint (hidden := true) "Try `exact hp`."
  exact hp

/-!
# Conclusion

This is the implication level again. `exact hpq hp` and the pair `apply hpq`, `exact hp` are the
same proof, read in opposite directions.

# On paper

To show $Q$, it suffices, since $P \Rightarrow Q$, to show $P$. And $P$ holds by hypothesis.
-/
