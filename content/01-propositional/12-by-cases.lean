import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: propositional.by-cases
title: The law of excluded middle
new_tactics: by_cases
---

# Intro

**Law of excluded middle.** For any proposition `p`, either `p` or `¬p` is true.

So we can always split a proof into two cases: the case where `p` holds and the case where it
does not. In Lean,

```
by_cases hp : p
```

produces two goals: one with `hp : p`, and one with `hp : ¬p`.
-/

/-- If $q$ follows from $p$ and also from $\neg p$, then $q$ is true. -/
theorem propositional_by_cases (p q : Prop) (h1 : p → q) (h2 : ¬p → q) : q := by
  hint "Split into two cases: `p` is true, or `p` is false."
  hint (hidden := true) "Try `by_cases hp : p`."
  by_cases hp : p
  · hint (hidden := true) "Try `exact h1 hp`."
    exact h1 hp
  · hint (hidden := true) "Try `exact h2 hp`."
    exact h2 hp

/-!
# Conclusion

`rcases` splits a hypothesis `p ∨ q` you already have; `by_cases` lets you split on *any*
proposition you like, with no hypothesis needed.
-/
