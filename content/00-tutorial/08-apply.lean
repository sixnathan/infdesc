import GameKit

/-!
---
id: tutorial.apply
title: Working backwards
new_tactics: apply
---

# Intro

`exact` builds a proof from the hypotheses. `apply` works backwards from the goal: if `h : A → B` and the goal is `B`, then `apply h` replaces the goal with `A`.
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

`apply` followed by `exact` gives the same proof as a single `exact`, read in the other direction.

# On paper

$P$ suffices for $Q$, and $P$ holds.
-/
