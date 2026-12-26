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
goal_form: intro hpq hnq
---

# Intro

Lean calls the book's ⊥, *contradiction*, `False`. The *negation* `¬p` means `p → False`.

To prove $\neg p$, assume $p$ and derive a contradiction.

```
intro ha
```

on a goal `¬a` gives `ha : a` and the goal `False`. And from `hna : ¬a` and `ha : a`,
`hna ha : False`.

Type `\not` or `\n` for ¬.
-/

/-- *Modus tollens*: if $p \Rightarrow q$ and $\neg q$, then $\neg p$. -/
theorem propositional_not_intro (p q : Prop) :
    (p → q) → ¬q → ¬p := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hpq hnq`."
  intro hpq hnq
  hint "How do you prove a negation?"
  hint (hidden := true) "Assume `p`. Try `intro hp`."
  intro hp
  hint "Now you must reach `False`. Which hypothesis can produce it?"
  hint (hidden := true) "`hnq` turns a proof of `q` into `False`."
  hint (hidden := true) "`hpq hp` proves `q`. Try `exact hnq (hpq hp)`."
  exact hnq (hpq hp)

/-!
# Conclusion

`apply hnq` works too. It turns the goal `False` into `q`, and `exact hpq hp` finishes. A proof of
`p → q` can also be written in place: `fun hp ↦ …` is the term form of `intro hp`.

# On paper

Assume $p \Rightarrow q$ and $\neg q$. To prove $\neg p$, suppose $p$. Then $q$ holds by modus ponens, which contradicts $\neg q$. So the assumption $p$ leads to a contradiction, and hence $\neg p$.
-/
