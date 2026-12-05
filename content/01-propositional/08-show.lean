import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: propositional.show
title: Saying what you mean
new_tactics: show
---

# Intro

Sometimes the goal is written in a way that hides its structure. The `show` tactic lets you
restate the goal in an equivalent form, as long as Lean agrees that the two forms mean the same
thing by definition.

For example, `¬¬p` is by definition `¬p → False`, so you may write

```
show ¬p → False
```

to make the implication visible. It is also good for readability: it tells the reader of the
proof what is being proved next.
-/

/-- If $p$ is true, then $\neg\neg p$ is true. -/
theorem propositional_show (p : Prop) (hp : p) : ¬¬p := by
  hint "Unfold one negation by restating the goal with `show`."
  hint (hidden := true) "Try `show ¬p → False`."
  show ¬p → False
  hint "Now it is an implication: assume its hypothesis."
  hint (hidden := true) "Try `intro hnp`."
  intro hnp
  hint (hidden := true) "Try `exact hnp hp`."
  exact hnp hp

/-!
# Conclusion

The converse, "if `¬¬p` then `p`", is also true, but it needs a new principle. You will meet
it in a few levels.
-/
