import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: propositional.not-intro
title: Proving "not"
new_definitions: Not False
---

# Intro

The book writes `⊥` for *contradiction*, a statement that is always false; Lean calls it
`False`. The *negation* `¬p` (read "not p") is defined to mean `p → False`: "if `p` were true,
we would get a contradiction".

**Strategy (proving a negation).** To prove `¬p`, assume `p` and derive a contradiction.

Since `¬p` is an implication, `intro hp` works on a goal `¬p`: it assumes `hp : p` and leaves
you to prove `False`. And if `hnq : ¬q` and `hq : q`, then `hnq hq : False`.

Type `¬` as `\not` or `\n`.
-/

/-- *Modus tollens*: if $p \Rightarrow q$ and $\neg q$, then $\neg p$. -/
theorem propositional_not_intro (p q : Prop) (hpq : p → q) (hnq : ¬q) : ¬p := by
  hint "To prove `¬p`, assume `p`. Use `intro`."
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "Now you must reach `False`. You know `¬q`, which turns a proof of `q` into `False`. Can you produce a proof of `q`?"
  hint (hidden := true) "`hpq hp` proves `q`, so `hnq (hpq hp)` proves `False`. Try `exact hnq (hpq hp)`."
  exact hnq (hpq hp)

/-!
# Conclusion

This argument is called *modus tollens*. You could also have written `apply hnq` to turn the
goal `False` into `q`, then `exact hpq hp`.
-/
