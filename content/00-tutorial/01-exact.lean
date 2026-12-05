import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: tutorial.exact
title: Hello, hypothesis
new_tactics: exact
---

# Intro

Every level gives you a goal to prove. Below the line `⊢` is what you must show; above it are
the hypotheses you may use.

Here the hypothesis `hp` says exactly what the goal asks for, so `exact hp` finishes the proof.
-/


/-- If `P` holds, then `P` holds. -/
theorem tutorial_exact (P : Prop) (hp : P) : P := by
  hint "The goal is `P`, and `hp : P` is a proof of exactly that. Try `exact hp`."
  exact hp

/-!
# Conclusion

`exact h` closes a goal when `h` proves precisely that goal.
-/
