import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: equivalence.iff-intro
title: If and only if
new_definitions: Iff
disabled_tactics: tauto
---

# Intro

`p ↔ q` means `(p → q) ∧ (q → p)`: `p` implies `q`, and `q` implies `p`.

**Strategy (proving a biconditional).** Prove both directions separately.

In Lean, `constructor` splits a goal `p ↔ q` into the two goals `p → q` and `q → p`.
Type `↔` as `\iff`.
-/

variable (p q : Prop)

/-- $p \wedge q$ is logically equivalent to $q \wedge p$. -/
theorem equivalence_iff_intro : p ∧ q ↔ q ∧ p := by
  hint "Split the equivalence into its two directions."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Assume `p ∧ q` and take it apart at once."
    hint (hidden := true) "Try `rintro ⟨hp, hq⟩`."
    rintro ⟨hp, hq⟩
    constructor
    · exact hq
    · exact hp
  · rintro ⟨hq, hp⟩
    constructor
    · exact hp
    · exact hq

/-!
# Conclusion

The two directions are often called (⇒) and (⇐), or "only if" and "if".
-/
