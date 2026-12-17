import GameKit

/-!
---
id: tutorial.goals
title: Reading the goal panel
---

# Intro

The *Goals* panel shows where your proof stands:

```
A B C : Prop
ha : A
hb : B
⊢ C
```

Each line above `⊢` is something you have: a name, a colon, and what it says. The first line
introduces three statements at once. Below `⊢` (read "show") is the goal.

Every tactic changes this panel, and the proof is finished when no goal is left. Writing a proof
in Lean means looking at the panel, choosing a tactic, and looking again.

Here the statements have names in words. Read the panel and pick the hypothesis you need.
-/


/-- If it is sunny, it is warm and it is windy, then it is warm. -/
theorem tutorial_goals (Sunny Warm Windy : Prop) (hs : Sunny) (hw : Warm) (hwi : Windy) :
    Warm := by
  hint "Three hypotheses sit above `⊢`. Which one matches the goal?"
  hint (hidden := true) "The goal is `Warm`, and `hw : Warm`."
  hint (hidden := true) "Try `exact hw`."
  exact hw

/-!
# Conclusion

Two hypotheses went unused. A hypothesis you may use is not one you must use.

# On paper

By hypothesis it is warm, which is what we had to show.
-/
