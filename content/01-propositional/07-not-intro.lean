import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Field.ZMod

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
you to prove `False`. And if `hna : ¬a` and `ha : a`, then `hna ha : False`.

Type `¬` as `\not` or `\n`.
-/

/-- *Modus tollens*: if $p \Rightarrow q$ and $\neg q$, then $\neg p$. -/
theorem propositional_not_intro (p q : Prop) (hpq : p → q) (hnq : ¬q) : ¬p := by
  hint "How do you prove a negation?"
  hint (hidden := true) "To prove `¬p`, assume `p`. Try `intro hp`."
  intro hp
  hint "Now you must reach `False`. Which hypothesis can produce `False`?"
  hint (hidden := true) "`hnq : ¬q` turns a proof of `q` into `False`. Can you produce a proof of `q`?"
  hint (hidden := true) "`hpq hp` proves `q`, so `hnq (hpq hp)` proves `False`. Try `exact hnq (hpq hp)`."
  exact hnq (hpq hp)

/-!
# Conclusion

This argument is called *modus tollens*. You could also have written `apply hnq` to turn the
goal `False` into `q`, then `exact hpq hp`.
-/
