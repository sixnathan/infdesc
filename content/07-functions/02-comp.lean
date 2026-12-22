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
id: functions.comp
title: Composition
new_tactics: dsimp
new_theorems: Function.comp_apply
new_definitions: Function.comp
disabled_tactics: simp
---

# Intro

**Definition.** Given $f \colon X \to Y$ and $g \colon Y \to Z$, the *composite*
$g \circ f \colon X \to Z$ is defined by $(g \circ f)(x) = g(f(x))$: apply $f$ first, then $g$, so
read it right to left. It needs the codomain of $f$ to be the domain of $g$, and order matters:
with $f(x) = x + 1$ and $g(x) = x^2$, $(g \circ f)(2) = 9$ but $(f \circ g)(2) = 5$. Lean writes
`g ∘ f`, and `(g ∘ f) x = g (f x)`.

Type `\o` for ∘.

```
dsimp
```

takes steps that hold *by definition*. It unfolds `∘` and plugs arguments into `fun`s, so
`(fun x ↦ 2 * x) 5` becomes `2 * 5`.
-/

/-- If $f(x) = x + 3$ and $g(x) = 2x$, then $(g \circ f)(x) = 2x + 6$. -/
theorem functions_comp :
    (fun x : ℤ ↦ 2 * x) ∘ (fun x ↦ x + 3) = (fun x ↦ 2 * x + 6) := by
  hint "Two functions are equal. How did you start last time?"
  hint (hidden := true) "Try `funext x`."
  funext x
  hint "A composite is applied to `x`. Can you make it plainer?"
  hint (hidden := true) "Unfold the composite with the new tactic."
  hint (hidden := true) "Try `dsimp`."
  dsimp
  hint "What kind of statement is left?"
  hint (hidden := true) "Try `ring`."
  ring

/-!
# Conclusion

`dsimp` never changes what the goal means, since every step holds by definition. `dsimp at h`
works on a hypothesis.

# On paper

Write $f(x) = x + 3$ and $g(x) = 2x$. Let $x \in \mathbb{Z}$. By the definition of composition,
$$(g \circ f)(x) = g(f(x)) = g(x + 3) = 2(x + 3) = 2x + 6.$$
Since this holds for every $x \in \mathbb{Z}$, function extensionality gives $g \circ f = (x \mapsto 2x + 6)$.
-/
