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
id: countable.injection
title: Injecting into a countable set
new_theorems: Function.Injective.countable
goal_form: intro hf
---

# Intro

If `f : α → β` is injective and `β` is countable, then so is `α`: label `a` by the label of
`f a`.

```
Function.Injective.countable [Countable β] (hf : Function.Injective f) : Countable α
```

The square brackets mean Lean finds the proof that `β` is countable itself. Since the name starts
with `Function.Injective`, `hf.countable` works too.
-/

/-- If $f : \alpha \to \beta$ is injective and $\beta$ is countable, then $\alpha$ is countable. -/
theorem countable_injection {α β : Type} [Countable β] (f : α → β) :
    Function.Injective f → Countable α := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint "Which theorem in your inventory matches this goal exactly?"
  hint (hidden := true) "`Function.Injective.countable` applies to `hf`."
  hint (hidden := true) "Try `exact hf.countable`."
  exact hf.countable

/-!
# Conclusion

In particular, a subset of a countable set is countable: the inclusion map is injective.

# On paper
Since $\beta$ is countable there is an injection $g : \beta \to \mathbb{N}$. The composite $g \circ f : \alpha \to \mathbb{N}$ is injective, being a composite of injections: if $g(f(a)) = g(f(a'))$ then $f(a) = f(a')$, so $a = a'$. Hence $\alpha$ is countable.
-/
