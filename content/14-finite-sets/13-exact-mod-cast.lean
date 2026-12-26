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
id: finite-sets.exact-mod-cast
title: Exact, up to casts
new_tactics: exact_mod_cast
disabled_tactics: omega linarith nlinarith
goal_form: intro h
---

# Intro

When the right fact is in `ℕ` but the goal is in `ℤ`,

```
exact_mod_cast hab
```

is `exact hab` up to casts. It normalises the casts in `hab` and the goal, then checks they match.
-/

/-- If $|s| + 1 < |t|$ in $\mathbb{N}$, then the same holds in $\mathbb{Z}$. -/
theorem finite_sets_exact_mod_cast (s t : Finset ℕ) :
    s.card + 1 < t.card → (s.card : ℤ) + 1 < t.card := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Compare the hypothesis `h` with the goal."
  hint (hidden := true) "`h` is the goal without casts."
  hint (hidden := true) "Try `exact_mod_cast h`."
  exact_mod_cast h

/-!
# Conclusion

The `1` became `(1 : ℤ)` by itself: `exact_mod_cast` knows that `↑(a + 1) = ↑a + 1`.

# On paper
The inclusion $\mathbb{N} \subseteq \mathbb{Z}$ respects addition and order: the integer $|s| + 1$ is the same number as the natural number $|s| + 1$, and the order on $\mathbb{Z}$ extends that on $\mathbb{N}$. So the hypothesis $|s| + 1 < |t|$ in $\mathbb{N}$ is the required inequality in $\mathbb{Z}$.
-/
