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
id: equivalence-relations.kernel
title: Same value, same class
new_definitions: Equivalence
blocked_theorems: Equivalence.of_isEquiv InvImage.equivalence equivalence_iff_isEquiv
---

# Intro

**Definition.** A relation $R$ is an *equivalence relation* if it is reflexive, symmetric and
transitive. It behaves like "is the same as, in some respect": same remainder, same colour, same
value under $f$. `Equivalence R` bundles the three:

```
refl  : ∀ x, R x x
symm  : ∀ {x y}, R x y → R y x
trans : ∀ {x y z}, R x y → R y z → R x z
```

The braces mark *implicit* arguments. Lean fills them in when you use `symm`, and `intro x y h`
still introduces them when you prove it. `constructor` splits `Equivalence R` into the three
goals.
-/

/-- For any function $f$, the relation $f(x) = f(y)$ is an equivalence relation. -/
theorem eqrel_kernel {X Y : Type*} (f : X → Y) : Equivalence (fun x y => f x = f y) := by
  hint "There are three properties to prove."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Reflexivity: anything is equal to itself."
    hint (hidden := true) "Try `intro x`, then `rfl`."
    intro x
    rfl
  · hint "Symmetry: introduce two elements and the hypothesis."
    hint (hidden := true) "Try `intro x y h`."
    intro x y h
    hint "The goal is `h` the wrong way round."
    hint (hidden := true) "Try `exact h.symm`."
    exact h.symm
  · hint "Transitivity: introduce everything."
    hint (hidden := true) "Try `intro x y z h1 h2`."
    intro x y z h1 h2
    hint "Rewrite `f x` step by step until it reads `f z`."
    hint (hidden := true) "Try `rw [h1, h2]`."
    rw [h1, h2]

/-!
# Conclusion

This relation is the *kernel* of `f`. Every equivalence relation is one: the kernel of the map
sending each element to its class.

# On paper
Write $x \sim y$ for $f(x) = f(y)$. We check the three properties. Reflexive: for any $x$, $f(x) = f(x)$, so $x \sim x$. Symmetric: if $x \sim y$ then $f(x) = f(y)$, so $f(y) = f(x)$, that is, $y \sim x$. Transitive: if $x \sim y$ and $y \sim z$ then $f(x) = f(y) = f(z)$, so $x \sim z$. Hence $\sim$ is an equivalence relation.
-/
