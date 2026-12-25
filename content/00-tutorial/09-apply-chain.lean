import GameKit

/-!
---
id: tutorial.apply-chain
title: A chain of reasons
---

# Intro

Each `apply` steps back along one implication, so a chain of implications takes one `apply` per link. Text after `--` is a *comment*, which Lean ignores.
-/


/-- If $P$, $P \Rightarrow Q$, $Q \Rightarrow R$ and $R \Rightarrow S$ hold, then $S$ holds. -/
theorem tutorial_apply_chain (P Q R S : Prop) (hp : P) (hpq : P → Q) (hqr : Q → R)
    (hrs : R → S) : S := by
  hint "Which hypothesis ends in `S`?"
  hint (hidden := true) "`hrs`: back to `R`."
  hint (hidden := true) "Try `apply hrs`."
  apply hrs
  hint "Now `R`."
  hint (hidden := true) "Try `apply hqr`."
  apply hqr
  hint "Now `Q`."
  hint (hidden := true) "Try `apply hpq`."
  apply hpq
  hint "Now `P`."
  hint (hidden := true) "Try `exact hp`."
  exact hp

/-!
# Conclusion

Backward and forward proofs are equally valid.

# On paper

$P$ gives $Q$, then $R$, then $S$.
-/
