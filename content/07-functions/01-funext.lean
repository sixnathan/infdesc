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
id: functions.funext
title: Function equality
new_tactics: funext
---

# Intro

**Definition.** Functions $f, g \colon X \to Y$ are *equal* when they agree on every input:
$$f = g \iff \forall x \in X,\ f(x) = g(x)$$
Only the values count, not how the rule is written: $x \mapsto 2x$ and $x \mapsto x + x$ are the
same function on $\mathbb{Z}$. Lean writes the function $x \mapsto 2x$ as `fun x ↦ 2 * x`; type
`\mapsto` for ↦, or write `=>`.

```
funext y
```

introduces an arbitrary `y` and leaves `f y = g y`. It is `ext` for functions.
-/

/-- The functions $x \mapsto (x+1)^2$ and $x \mapsto x^2 + 2x + 1$ on $\mathbb{Z}$ are equal. -/
theorem functions_funext : (fun x : ℤ ↦ (x + 1) ^ 2) = (fun x ↦ x ^ 2 + 2 * x + 1) := by
  hint "How do you show two functions are equal?"
  hint (hidden := true) "Compare them at an arbitrary input."
  hint (hidden := true) "Try `funext x`."
  funext x
  hint "What kind of statement is left?"
  hint (hidden := true) "An identity of integers: a job for algebra."
  hint (hidden := true) "Try `ring`."
  ring

/-!
# Conclusion

A function is its values, not the formula that describes it.

# On paper

Both functions have domain and codomain $\mathbb{Z}$, so by function extensionality it suffices to show that they agree at every input. Let $x \in \mathbb{Z}$. Expanding the square, $(x+1)^2 = x^2 + 2x + 1$. Hence the two functions are equal.
-/
