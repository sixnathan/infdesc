import GameKit

/-!
---
id: tutorial.apply
title: Working backwards
new_tactics: apply
---

# Intro

`apply h` with `h : A → B`: goal `B` becomes `A`.
-/


/-- If $P$ and $P \Rightarrow Q$ hold, then $Q$ holds. -/
theorem tutorial_apply (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  hint "Which one ends in `Q`?"
  hint (hidden := true) "`hpq`: leaves `P`."
  hint (hidden := true) "Try `apply hpq`."
  apply hpq
  hint "Now `P`."
  hint (hidden := true) "Try `exact hp`."
  exact hp

/-!
# Conclusion

Same as `exact hpq hp`, backwards.

# On paper

$P$ suffices for $Q$, and $P$ holds.
-/
