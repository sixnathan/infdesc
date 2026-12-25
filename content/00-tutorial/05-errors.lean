import GameKit

/-!
---
id: tutorial.errors
title: When Lean says no
---

# Intro

A wrong step is underlined in red, and the problem is explained under *Messages*. A *type mismatch* means that a proof of one statement was given where a proof of another was expected.
-/


/-- If $P$, $P \Rightarrow R$ and $Q \Rightarrow R$ hold, then $R$ holds. -/
theorem tutorial_errors (P Q R : Prop) (hp : P) (hpr : P → R) (hqr : Q → R) : R := by
  hint "Two end in `R`. Which can you feed?"
  hint (hidden := true) "No proof of `Q`; `hp` proves `P`."
  hint (hidden := true) "Try `exact hpr hp`."
  exact hpr hp

/-!
# Conclusion

`Unknown identifier` means a name that does not exist, often a misspelling.

# On paper

$P$ and $P \Rightarrow R$ give $R$.
-/
