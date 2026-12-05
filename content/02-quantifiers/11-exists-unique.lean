import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: quantifiers.exists-unique
title: Exactly one
disabled_tactics: tauto
---

# Intro

The book writes `∃! x, P x` for "there is a *unique* `x` such that `P x`". It means two things:

1. *existence*: some `a` satisfies `P a`; and
2. *uniqueness*: any `y` with `P y` is equal to `a`.

Written out, `∃! x, P x` is `∃ x, P x ∧ ∀ y, P y → y = x`, and that is how the statement below
is phrased.

**Strategy (proving unique existence).** Exhibit a witness `a`, show `P a`, then let `y` be
arbitrary with `P y` and prove `y = a`. The anonymous constructor with `refine` fits this
shape perfectly.
-/

variable (α : Type) (P : α → Prop)

/-- If any two objects satisfying $P$ are equal, and $P(a)$ holds, then there is a unique
$x$ satisfying $P(x)$. -/
theorem quantifiers_exists_unique (h : ∀ x y, P x → P y → x = y) (a : α) (ha : P a) :
    ∃ x, P x ∧ ∀ y, P y → y = x := by
  hint "Provide the witness `a` and the existence part `ha`, leaving uniqueness as a hole."
  hint (hidden := true) "Try `refine ⟨a, ha, ?_⟩`."
  refine ⟨a, ha, ?_⟩
  hint "Uniqueness: take an arbitrary `y` with `P y`."
  hint (hidden := true) "Try `intro y hy`."
  intro y hy
  hint (hidden := true) "Try `exact h y a hy ha`."
  exact h y a hy ha

/-!
# Conclusion

Uniqueness proofs usually look like this: assume a second object with the same property and
show it equals the first.
-/
