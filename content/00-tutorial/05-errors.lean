import GameKit

/-!
---
id: tutorial.errors
title: When Lean says no
---

# Intro

Wrong step: red underline, reason under *Messages*.

Try `exact hqr hp` first.
-/


/-- If $P$, $P \Rightarrow R$ and $Q \Rightarrow R$ hold, then $R$ holds. -/
theorem tutorial_errors (P Q R : Prop) (hp : P) (hpr : P → R) (hqr : Q → R) : R := by
  hint "Two end in `R`. Which can you feed?"
  hint (hidden := true) "No proof of `Q`; `hp` proves `P`."
  hint (hidden := true) "Try `exact hpr hp`."
  exact hpr hp

/-!
# Conclusion

The message names the mismatch.

# On paper

$P$ and $P \Rightarrow R$ give $R$.
-/
