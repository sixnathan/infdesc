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
id: propositional.have
title: Intermediate steps
new_tactics: have
---

# Intro

Written proofs are full of sentences like "we first show that `q` holds". Once `q` is
established, it can be used as often as we like.

In Lean, `have` does this. Writing

```
have hq : q := hpq hp
```

adds a new hypothesis `hq : q`, proved by the term after `:=`. Here `hpq hp` means "apply the
implication `hpq : p → q` to the proof `hp : p`" — this is *modus ponens*, the strategy for
using an implication.

You can also write `have hq : q` on its own line, without `:=`; then Lean asks you to prove
`q` first, and afterwards continues with `hq` available.
-/

/-- If $p$, $p \Rightarrow q$ and $q \Rightarrow r$ all hold, then $q \wedge r$ holds. -/
theorem propositional_have (p q r : Prop) (hp : p) (hpq : p → q) (hqr : q → r) : q ∧ r := by
  hint "Both halves of the goal need `q`. Establish it once with `have`."
  hint (hidden := true) "Try `have hq : q := hpq hp`."
  have hq : q := hpq hp
  constructor
  · exact hq
  · hint "Apply `hqr` to `hq`."
    hint (hidden := true) "Try `exact hqr hq`."
    exact hqr hq

/-!
# Conclusion

If `h : p → q` and `hp : p`, then `h hp : q`. Implications behave like functions: feed in a
proof of the hypothesis, get out a proof of the conclusion.
-/
