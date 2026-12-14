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
id: tutorial.exact
title: Hello, hypothesis
new_tactics: exact
---

# Intro

Every level is a theorem to prove. A statement looks like this:

```
theorem name (A : Prop) (h : A) : A
```

After the name come the *hypotheses*, each in brackets. `A : Prop` says `A` is a statement
(a *proposition*), something that can be true or false. `h : A` says `h` is a proof of `A`:
you may take `A` as given. After the last `:` comes the *goal*, what you must prove.

A proof is a list of *tactics*, one per line. The first one:

```
exact h
```

closes the goal when the hypothesis `h` says exactly what the goal says.
-/


/-- If $P$ holds, then $P$ holds. -/
theorem tutorial_exact (P : Prop) (hp : P) : P := by
  hint "Is there a hypothesis that says exactly what the goal says?"
  hint (hidden := true) "`hp : P` is a proof of `P`, and `P` is the goal."
  hint (hidden := true) "Try `exact hp`."
  exact hp

/-!
# Conclusion

When no goal is left, the proof is complete. Names like `hp` are only labels: `h` for
"hypothesis", `p` for what it proves. Lean would accept any name.

# On paper

We are given that $P$ holds, and $P$ is what we had to prove.
-/
