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
id: injections.left-inverse
title: Left inverses
new_theorems: Function.LeftInverse.injective
disabled_theorems: Function.LeftInverse.injective
new_definitions: Function.LeftInverse
blocked_theorems: Function.RightInverse.injective Function.HasLeftInverse.injective
goal_form: intro hg
---

# Intro

**Definition.** Let $f \colon X \to Y$ and $g \colon Y \to X$. Then $g$ is a *left inverse* of
$f$ if $g \circ f = \mathrm{id}_X$:
$$\forall x \in X,\ g(f(x)) = x$$
$g$ undoes $f$. ($g$ is written to the left of $f$.) For example, on $\mathbb{N}$, $g(n) = n - 1$
(with $0 - 1 = 0$) is a left inverse of $f(n) = n + 1$. Lean writes `Function.LeftInverse g f`.
-/

/-- If $f$ has a left inverse, then $f$ is injective. -/
theorem injections_left_inverse {X Y : Type} (f : X → Y) (g : Y → X) :
    Function.LeftInverse g f → Function.Injective f := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hg`."
  intro hg
  hint "Unfold what injectivity asks for."
  hint (hidden := true) "Try `intro a b h`."
  intro a b h
  hint "`hg a` says `g (f a) = a`. Keep it with `have`."
  hint (hidden := true) "Try `have ha := hg a`."
  have ha := hg a
  hint "Rewrite `ha` with `h`, then with `hg b`."
  hint (hidden := true) "Try `rw [h, hg b] at ha`."
  rw [h, hg b] at ha
  hint "`ha` now says `b = a`."
  hint (hidden := true) "Try `rw [ha]`."
  rw [ha]

/-!
# Conclusion

A `calc` chain works too:

```
calc a = g (f a) := (hg a).symm
  _ = g (f b) := by rw [h]
  _ = b := hg b
```

# On paper

Let $a, b \in X$ and suppose $f(a) = f(b)$. Since $g(f(x)) = x$ for every $x \in X$,
$$a = g(f(a)) = g(f(b)) = b.$$
Hence $f$ is injective.
-/
