import GameKit

/-!
---
id: tutorial.nested
title: One step after another
---

# Intro

`g (f ha)`: inside first.
-/


/-- If $P$, $P \Rightarrow Q$ and $Q \Rightarrow R$ hold, then $R$ holds. -/
theorem tutorial_nested (P Q R : Prop) (hp : P) (hpq : P → Q) (hqr : Q → R) : R := by
  hint "Which one ends in `R`?"
  hint (hidden := true) "`hpq hp` proves `Q`."
  hint (hidden := true) "Try `exact hqr (hpq hp)`."
  exact hqr (hpq hp)

/-!
# Conclusion

Read from the inside out.

# On paper

$P$ gives $Q$, and $Q$ gives $R$.
-/
