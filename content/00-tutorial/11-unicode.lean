import GameKit

/-!
---
id: tutorial.unicode
title: Typing symbols
goal_form: intro h₁ h₂
---

# Intro

Symbols such as `→` and `₁` are typed as a backslash followed by a name; the editor replaces them as you type.

| type | get |
|---|---|
| `\to` | → |
| `\and` `\or` `\not` | ∧ ∨ ¬ |
| `\1` `\2` | ₁ ₂ |
-/


/-- If $Q \Rightarrow R$ and $P \Rightarrow Q$ hold, then $P \Rightarrow R$ holds. -/
theorem tutorial_unicode (P Q R : Prop) :
    (Q → R) → (P → Q) → (P → R) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h₁ h₂`."
  intro h₁ h₂
  hint "Assume first."
  hint (hidden := true) "Assume `P`."
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "Which ends in `R`? Type `h\\1`."
  hint (hidden := true) "`h₁`: back to `Q`."
  hint (hidden := true) "Try `apply h₁` (typed `apply h\\1`)."
  apply h₁
  hint "Which ends in `Q`?"
  hint (hidden := true) "`h₂` needs `{hp}`."
  hint (hidden := true) "Try `exact h₂ {hp}`."
  exact h₂ hp

/-!
# Conclusion

Implication is *transitive*: $P \Rightarrow Q$ and $Q \Rightarrow R$ give $P \Rightarrow R$.

# On paper

$P$ gives $Q$, then $R$.
-/
