import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: quantifiers.specialize
title: Specialising
new_tactics: specialize
disabled_tactics: tauto
---

# Intro

When you want to use a universal hypothesis for one particular object, you can replace it by
that instance. If `h : ∀ x, P x → Q x` and `a` is an object, then

```
specialize h a
```

turns `h` into `h : P a → Q a`.
-/

variable (α : Type) (P Q : α → Prop)

/-- If every $x$ with $P(x)$ satisfies $Q(x)$, and $P(a)$ holds, then $Q(a)$ holds. -/
theorem quantifiers_specialize (h : ∀ x, P x → Q x) (a : α) (ha : P a) : Q a := by
  hint "Specialise `h` to the object `a`."
  hint (hidden := true) "Try `specialize h a`."
  specialize h a
  hint "Now `h` is an ordinary implication."
  hint (hidden := true) "Try `exact h ha`."
  exact h ha

/-!
# Conclusion

`specialize` replaces the general hypothesis, so afterwards the original `∀` statement is
gone. If you still need it, use `have ha' := h a` instead, which keeps `h`. And as in the
last level, `exact h a ha` would have done everything in one step.
-/
