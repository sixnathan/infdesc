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
id: propositional.or-elim
title: Proof by cases
new_tactics: rcases
---

# Intro

**Strategy (assuming a disjunction).** If you know `p ∨ q`, you do not know *which* of the two
is true. So you split the proof into two cases: first assume `p` and prove the goal, then
assume `q` and prove the goal again. This is *proof by cases*.

In Lean, if `h : p ∨ q`, then

```
rcases h with hp | hq
```

produces two goals. In the first you have `hp : p`; in the second you have `hq : q`. The bar
`|` separates the two cases.
-/

/-- Disjunction is symmetric: if $p \vee q$ then $q \vee p$. -/
theorem propositional_or_elim (p q : Prop) (h : p ∨ q) : q ∨ p := by
  hint "What can you do with a hypothesis of the form `p ∨ q`?"
  hint (hidden := true) "You do not know which of `p`, `q` holds, so split into cases."
  hint (hidden := true) "Try `rcases h with hp | hq`."
  rcases h with hp | hq
  · hint "In this case you know `p`. Which side of the goal is that?"
    hint (hidden := true) "Try `right`, then `exact hp`."
    right
    exact hp
  · hint "In this case you know `q`. Which side of the goal is that?"
    hint (hidden := true) "Try `left`, then `exact hq`."
    left
    exact hq

/-!
# Conclusion

`rcases` and `obtain` understand the same patterns: `⟨hp, hq⟩` takes apart an "and",
`hp | hq` splits an "or". In fact `obtain ⟨hp, hq⟩ := h` and `rcases h with ⟨hp, hq⟩` do the
same thing. Use whichever reads better.
-/
