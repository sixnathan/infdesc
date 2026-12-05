import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: equivalence.contrapose-quant
title: Contraposition with quantifiers
disabled_tactics: tauto
---

# Intro

Contraposition shines when the negated statements become simpler after pushing negations. Here
the contrapositive of "`¬q` implies that no `x` satisfies `P`" is "if some `x` satisfies `P`,
then `q`" — which is just what `h` says.
-/

variable (α : Type) (P : α → Prop) (q : Prop)

/-- If the existence of an $x$ with $P(x)$ implies $q$, then $\neg q$ implies that $\neg P(x)$
for all $x$. -/
theorem equivalence_contrapose_quant (h : (∃ x, P x) → q) : ¬q → ∀ x, ¬ P x := by
  hint "Assume `¬q`."
  hint (hidden := true) "Try `intro hnq`."
  intro hnq
  hint "Take the contrapositive. Look at what the new hypothesis and goal become."
  hint (hidden := true) "Try `contrapose! hnq`."
  contrapose! hnq
  hint (hidden := true) "Try `exact h hnq`."
  exact h hnq

/-!
# Conclusion

`contrapose!` negated the goal `∀ x, ¬ P x` and pushed the negation through, giving
`∃ x, P x`.
-/
