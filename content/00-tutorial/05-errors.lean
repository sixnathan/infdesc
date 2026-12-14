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
id: tutorial.errors
title: When Lean says no
---

# Intro

A wrong step does no harm. Lean underlines it in red and explains in the *Messages* panel:

```
Type mismatch
  hb
has type
  B
but is expected to have type
  A
```

You offered `hb`, a proof of `B`, where a proof of `A` was needed. Compare the two types and
choose something that fits.

Two other messages you will meet:

- `Unknown identifier`: a name that does not exist. Check the spelling; `hP` is not `hp`.
- `Application type mismatch`: a function got the wrong input.

Fix the line, and the red goes away.
-/


/-- If $P$, $P \Rightarrow R$ and $Q \Rightarrow R$ hold, then $R$ holds. -/
theorem tutorial_errors (P Q R : Prop) (hp : P) (hpr : P → R) (hqr : Q → R) : R := by
  hint "Two hypotheses end in `R`. Which one can you feed with what you have?"
  hint (hidden := true) "`hqr` needs a proof of `Q`, and you have none. `hpr` needs a proof of `P`."
  hint (hidden := true) "Try `exact hpr hp`."
  exact hpr hp

/-!
# Conclusion

Had you written `exact hqr hp`, Lean would say *Application type mismatch: the argument `hp`
has type `P` but is expected to have type `Q`*. An error message names the mismatch; that is
usually enough to find the fix.

# On paper

We know $P$ and $P \Rightarrow R$, so $R$ holds. (The hypothesis $Q \Rightarrow R$ does not help,
since we do not know $Q$.)
-/
