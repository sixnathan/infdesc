import GameKit

/-!
---
id: tutorial.boss
title: "Sharing an assumption"
---

# Intro

This level combines `intro`, `apply` and `exact`. Brackets in the goal group the statements to be assumed.
-/


/-- If $P \Rightarrow (Q \Rightarrow R)$ and $P \Rightarrow Q$, then $P \Rightarrow R$. -/
theorem tutorial_sharing_assumption (P Q R : Prop) : (P → Q → R) → (P → Q) → P → R := by
  hint "How many arrows?"
  hint (hidden := true) "Three. Name them all."
  hint (hidden := true) "Try `intro hpqr hpq hp`."
  intro hpqr hpq hp
  hint "Which ends in `R`?"
  hint (hidden := true) "`{hpqr}`: leaves `P` and `Q`."
  hint (hidden := true) "Try `apply {hpqr}`."
  apply hpqr
  hint "First `P`."
  hint (hidden := true) "Try `exact {hp}`."
  exact hp
  hint "`Q`: which one makes it?"
  hint (hidden := true) "`{hpq} {hp}`."
  hint (hidden := true) "Try `exact {hpq} {hp}`."
  exact hpq hp

/-!
# Conclusion

The next world adds "and", "or" and "not".

# On paper

Assume all three. $P$ gives $Q$; then $P$ and $Q$ give $R$.
-/
