import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: equivalence.contrapose
title: The contrapositive
new_tactics: contrapose!
disabled_tactics: tauto
---

# Intro

The *contrapositive* of `p → q` is `¬q → ¬p`. They are logically equivalent.

**Strategy (proof by contraposition).** To prove `p → q`, assume `¬q` and prove `¬p`.

In Lean, when you have `hp : p` and the goal is `q`,

```
contrapose! hp
```

swaps them: the hypothesis becomes `hp : ¬q` and the goal becomes `¬p`. The `!` means that the
negations are then pushed inside, as `push Not` would.
-/

variable (p q : Prop)

/-- If $\neg q \Rightarrow \neg p$, then $p \Rightarrow q$. -/
theorem equivalence_contrapose (h : ¬q → ¬p) : p → q := by
  hint "Assume `p` first."
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "Now swap the roles of `hp` and the goal."
  hint (hidden := true) "Try `contrapose! hp`."
  contrapose! hp
  hint (hidden := true) "Try `exact h hp`."
  exact h hp

/-!
# Conclusion

Don't confuse the contrapositive `¬q → ¬p` with the *converse* `q → p`. The converse is a
different statement and may well be false.
-/
