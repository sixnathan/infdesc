import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: quantifiers.alternation
title: Swapping quantifiers
disabled_tactics: tauto
---

# Intro

A predicate can have more than one variable: `R x y` might say "`x` loves `y`", or
"`x ≤ y`".

As you saw last level, the order of `∀` and `∃` matters. One direction of swapping is always
valid, though: if there is one `x` that is related to every `y`, then every `y` is related to
some `x` — namely, that one.
-/

variable (α β : Type) (R : α → β → Prop)

/-- If some $x$ satisfies $R(x, y)$ for all $y$, then for every $y$ there is an $x$ with
$R(x, y)$. -/
theorem quantifiers_alternation (h : ∃ x, ∀ y, R x y) : ∀ y, ∃ x, R x y := by
  hint "Begin by naming the special `x` that `h` provides."
  hint (hidden := true) "Try `obtain ⟨x, hx⟩ := h`."
  obtain ⟨x, hx⟩ := h
  hint (hidden := true) "Now `intro y`."
  intro y
  hint (hidden := true) "Try `use x`, then `exact hx y`."
  use x
  exact hx y

/-!
# Conclusion

Would it work to `intro y` first and only then take `h` apart? Yes, here it would, because the
`x` from `h` does not depend on `y`. The converse statement, from `∀ y, ∃ x, R x y` to
`∃ x, ∀ y, R x y`, is false in general: each `y` may need a different `x`.
-/
