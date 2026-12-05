import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: equivalence.rw-eq
title: Rewriting with equations
disabled_tactics: tauto
---

# Intro

`rw` also works with equations. If `h : a = b`, then `rw [h]` replaces every `a` in the goal by
`b`. It always rewrites from left to right.

To rewrite from right to left (replace `b` by `a`), write `rw [← h]`. Type `←` as `\l`.

You can do several rewrites in a row: `rw [h1, h2]` is `rw [h1]` followed by `rw [h2]`.
-/

variable (α : Type) (P : α → Prop)

/-- If $a = b$, $c = b$ and $P(a)$, then $P(c)$. -/
theorem equivalence_rw_eq (a b c : α) (hab : a = b) (hcb : c = b) (ha : P a) : P c := by
  hint "Rewrite `c` into `b`, and then `b` back into `a`. The second rewrite goes from right to left."
  hint (hidden := true) "Try `rw [hcb, ← hab]`."
  rw [hcb, ← hab]
  hint (hidden := true) "Try `exact ha`."
  exact ha

/-!
# Conclusion

You could also have rewritten the hypothesis instead: `rw [hab, ← hcb] at ha` turns `ha`
into `P c`.
-/
