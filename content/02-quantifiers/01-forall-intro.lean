import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: quantifiers.forall-intro
title: For all
new_definitions: Forall
disabled_tactics: tauto
---

# Intro

**Strategy (proving a universal statement).** To prove `∀ x, P x`, let `x` be arbitrary and
prove `P x`. Since you assumed nothing about `x`, the argument works for every `x`.

In Lean this is `intro x`, the same tactic you use for implications.

**Strategy (assuming a universal statement).** If `h : ∀ x, P x`, then `P a` holds for any
particular `a` you like, and Lean writes the proof of it as `h a`.

Type `∀` as `\forall` or `\all`.
-/

variable (α : Type) (P Q : α → Prop)

/-- If every $x$ satisfies both $P(x)$ and $Q(x)$, then every $x$ satisfies $Q(x)$. -/
theorem quantifiers_forall_intro (h : ∀ x, P x ∧ Q x) : ∀ x, Q x := by
  hint "Start with an arbitrary `x`."
  hint (hidden := true) "Try `intro x`."
  intro x
  hint "Now `h x` is a proof of `P x ∧ Q x`. Take it apart."
  hint (hidden := true) "Try `obtain ⟨hp, hq⟩ := h x`."
  obtain ⟨hp, hq⟩ := h x
  exact hq

/-!
# Conclusion

The name after `intro` is your choice. It is a *bound* variable in the statement: `∀ x, Q x`
and `∀ y, Q y` say exactly the same thing.
-/
