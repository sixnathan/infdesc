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
id: injections.injective-comp
title: Composing injections
new_theorems: Function.Injective.comp
disabled_theorems: Function.Injective.comp
blocked_theorems: Function.Injective.of_comp_iff
disabled_tactics: tauto
goal_form: intro hf hg
---

# Intro

A hypothesis `hp : Function.Injective p` is a function too: from `h : p u = p v` it gives
`hp h : u = v`.

```
apply hp
```

turns a goal `u = v` into `p u = p v`.
-/

/-- If $f$ and $g$ are injective, so is $g \circ f$. -/
theorem injections_injective_comp {X Y Z : Type} (f : X → Y) (g : Y → Z) :
    Function.Injective f → Function.Injective g → Function.Injective (g ∘ f) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf hg`."
  intro hf hg
  hint "Unfold what injectivity of `g ∘ f` asks for."
  hint (hidden := true) "Try `intro a b h`."
  intro a b h
  hint "Which hypothesis concludes `a = b`?"
  hint (hidden := true) "Proving `f a = f b` is enough, since `f` is injective."
  hint (hidden := true) "Try `apply hf`."
  apply hf
  hint "Do the same again, one function further out."
  hint (hidden := true) "Proving `g (f a) = g (f b)` is enough."
  hint (hidden := true) "Try `apply hg`, then `exact h`."
  apply hg
  exact h

/-!
# Conclusion

With dot notation the library proof is `hg.comp hf`.

# On paper

Let $a, b \in X$ and suppose $(g \circ f)(a) = (g \circ f)(b)$, that is, $g(f(a)) = g(f(b))$. Since $g$ is injective, $f(a) = f(b)$. Since $f$ is injective, $a = b$. Hence $g \circ f$ is injective.
-/
