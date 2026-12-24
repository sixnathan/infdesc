import GameKit

/-!
---
id: tutorial.apply-two
title: Two things to show
---

# Intro

`apply h` with `h : A → B → C`: two goals, `A` and `B`. Tactics act on the first.
-/


/-- If $P$, $Q$ and $P \Rightarrow (Q \Rightarrow R)$ hold, then $R$ holds. -/
theorem tutorial_apply_two (P Q R : Prop) (hp : P) (hq : Q) (h : P → Q → R) : R := by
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

Forwards: `exact h hp hq`.

# On paper

$P$ and $Q$ suffice; both hold.
-/
