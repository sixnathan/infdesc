import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: quantifiers.not-exists
title: Nothing exists
disabled_tactics: tauto
---

# Intro

How do negation and quantifiers interact? If there is *no* `x` with `P x`, then every `x`
fails to satisfy `P`.

Remember that `¬ P x` means `P x → False`, so after `intro x` you can `intro` again.
-/

variable (α : Type) (P : α → Prop)

/-- If no $x$ satisfies $P(x)$, then $\neg P(x)$ for all $x$. -/
theorem quantifiers_not_exists (h : ¬ ∃ x, P x) : ∀ x, ¬ P x := by
  hint "Introduce an arbitrary `x`, and the assumption `P x`."
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "You need `False`, and `h` turns a proof of `∃ x, P x` into `False`."
  hint (hidden := true) "Try `apply h`."
  apply h
  hint (hidden := true) "Try `use x`."
  use x

/-!
# Conclusion

`use x` closed the goal on its own: after choosing `x`, the remaining goal `P x` was exactly
the hypothesis `hx`.
-/
