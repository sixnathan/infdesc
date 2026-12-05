import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: equivalence.rw-iff
title: Rewriting
new_tactics: rw
disabled_tactics: tauto
---

# Intro

Equivalent statements are interchangeable. If `h : p ↔ q`, then

```
rw [h]
```

*rewrites* the goal, replacing every `p` in it by `q`. To rewrite a hypothesis `h2` instead,
write `rw [h] at h2`.

After rewriting, `rw` tries to close the goal if it has become something like `q ↔ q`.
-/

variable (p q r : Prop)

/-- If $p \Leftrightarrow q$ and $q \wedge r$, then $p \wedge r$. -/
theorem equivalence_rw_iff (h : p ↔ q) (hqr : q ∧ r) : p ∧ r := by
  hint "Replace `p` by `q` in the goal."
  hint (hidden := true) "Try `rw [h]`."
  rw [h]
  hint (hidden := true) "Try `exact hqr`."
  exact hqr

/-!
# Conclusion

Here `rw` saved you from taking `hqr` apart and reassembling it. Rewriting really pays off
when the statement being replaced is buried deep inside a large formula.
-/
