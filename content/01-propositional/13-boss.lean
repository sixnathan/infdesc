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
id: propositional.boss
title: "Boss: De Morgan's law"
---

# Intro

Time for the boss of this world.

*De Morgan's laws* describe how negation interacts with "and" and "or". One of them says:
if `p` and `q` are not both true, then at least one of them is false.
-/

/-- De Morgan's law: $\neg(p \wedge q)$ implies $\neg p \vee \neg q$. -/
theorem propositional_boss (p q : Prop) (h : ¬(p ∧ q)) : ¬p ∨ ¬q := by
  hint "Can you tell yet which side of the goal to prove?"
  hint (hidden := true) "You cannot decide which side to prove until you know whether `p` holds. Split into cases."
  hint (hidden := true) "Try `by_cases hp : p`."
  by_cases hp : p
  · hint "If `p` is true, which of `¬p` and `¬q` can still hold?"
    hint (hidden := true) "If `p` is true, then `q` must be false. Which side of the goal is that?"
    hint (hidden := true) "Try `right`."
    right
    hint "How do you prove a negation?"
    hint (hidden := true) "To prove `¬q`, assume `q`: try `intro hq`."
    intro hq
    hint "Which hypothesis can produce `False`?"
    hint (hidden := true) "Now you have both `p` and `q`, which contradicts `h`."
    hint (hidden := true) "Try `apply h`, then prove `p ∧ q` with `constructor`."
    apply h
    constructor
    · exact hp
    · exact hq
  · hint "In this case `p` is false. Which side of the goal is that?"
    hint (hidden := true) "Here `hp : ¬p` is exactly the left side. Try `left`."
    left
    exact hp

/-!
# Conclusion

Well done! Notice that the first case needed `by_cases`: without the law of excluded middle,
this direction of De Morgan's law cannot be proved. The other direction, from `¬p ∨ ¬q` to
`¬(p ∧ q)`, needs only `rcases` and `intro`. Try proving it on paper.
-/
