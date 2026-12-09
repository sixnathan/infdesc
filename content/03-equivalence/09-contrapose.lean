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
