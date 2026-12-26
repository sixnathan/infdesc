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
title: "De Morgan's law"
goal_form: intro h
---

# Intro

*De Morgan's laws* describe how negation interacts with ∧ and ∨. This one says that if $p$
and $q$ are not both true, then at least one of them is false.
-/

/-- De Morgan's law: $\neg(p \wedge q)$ implies $\neg p \vee \neg q$. -/
theorem propositional_de_morgan (p q : Prop) :
    ¬(p ∧ q) → ¬p ∨ ¬q := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Can you tell yet which side of the goal to prove?"
  hint (hidden := true) "That depends on whether `p` holds. Split into cases."
  hint (hidden := true) "Try `by_cases hp : p`."
  by_cases hp : p
  · hint "If `p` is true, which of `¬p` and `¬q` can still hold?"
    hint (hidden := true) "Then `q` must be false. Which side is that?"
    hint (hidden := true) "Try `right`."
    right
    hint "How do you prove a negation?"
    hint (hidden := true) "Assume `q`. Try `intro hq`."
    intro hq
    hint "Which hypothesis can produce `False`?"
    hint (hidden := true) "Now you have `p` and `q`, which contradicts `h`."
    hint (hidden := true) "Try `apply h`, then `constructor`."
    apply h
    constructor
    · exact hp
    · exact hq
  · hint "Here `p` is false. Which side of the goal is that?"
    hint (hidden := true) "`hp : ¬p` is the left side. Try `left`."
    left
    exact hp

/-!
# Conclusion

This direction of De Morgan's law needs excluded middle, through `by_cases`. The converse,
from `¬p ∨ ¬q` to `¬(p ∧ q)`, needs only `rcases` and `intro`.

# On paper

Assume $\neg(p \wedge q)$. By the law of excluded middle, either $p$ or $\neg p$.

Suppose $p$. We show $\neg q$: suppose $q$. Then $p \wedge q$ holds, contradicting the hypothesis. Hence $\neg q$, so the right disjunct of $\neg p \vee \neg q$ is true.

Suppose $\neg p$. Then the left disjunct of $\neg p \vee \neg q$ is true.

In both cases $\neg p \vee \neg q$.
-/
