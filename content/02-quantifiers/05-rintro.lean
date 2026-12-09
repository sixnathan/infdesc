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
id: quantifiers.rintro
title: Introduce and take apart
new_tactics: rintro
disabled_tactics: tauto
---

# Intro

Very often you `intro` a hypothesis only to take it apart with `obtain` on the next line.
`rintro` does both at once: it introduces hypotheses and lets you write patterns for them.

```
rintro h ⟨x, hx⟩
```

introduces `h` as it is, and splits the second hypothesis (an `∃` or `∧`) into `x` and `hx`.
Patterns with `|` work too, giving one goal per case.
-/

variable (α : Type) (P Q : α → Prop)

/-- If $P(x) \Rightarrow Q(x)$ for all $x$, then the existence of an $x$ with $P(x)$ implies
the existence of an $x$ with $Q(x)$. -/
theorem quantifiers_rintro : (∀ x, P x → Q x) → (∃ x, P x) → ∃ x, Q x := by
  hint "Introduce both hypotheses, taking the second apart as you go."
  hint (hidden := true) "Try `rintro h ⟨x, hx⟩`."
  rintro h ⟨x, hx⟩
  hint (hidden := true) "Try `use x`, then `exact h x hx`."
  use x
  exact h x hx

/-!
# Conclusion

`rintro` is to `intro` what `obtain` is to `have`: the same move, plus a pattern.
-/
