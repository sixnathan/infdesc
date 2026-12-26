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
id: division.dvd-mul
title: Multiples of multiples
new_theorems: dvd_mul_right dvd_mul_left Dvd.dvd.mul_right Dvd.dvd.mul_left
disabled_theorems: dvd_mul_right dvd_mul_left Dvd.dvd.mul_right Dvd.dvd.mul_left
goal_form: intro h
---

# Intro

Unpack `hxy : x ∣ y` as usual, but write `rfl` where the equation's name would go:

```
obtain ⟨m, rfl⟩ := hxy
```

Lean then replaces `y` by `x * m` everywhere, which saves a rewrite.

Type `\<` `\>` for ⟨ ⟩.
-/

/-- If $a \mid b$ then $a \mid bc$. -/
theorem division_dvd_mul (a b c : ℤ) :
    a ∣ b → a ∣ b * c := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "What does `h` give you?"
  hint (hidden := true) "Some `k` with `b = a * k`."
  hint (hidden := true) "Try `obtain ⟨k, rfl⟩ := h`."
  obtain ⟨k, rfl⟩ := h
  hint "Which multiple of `a` is `a * k * c`?"
  hint (hidden := true) "Try `use k * c`."
  use k * c
  hint (hidden := true) "Only algebra is left. Try `ring`."
  ring

/-!
# Conclusion

Unpack, `use` a witness, let `ring` check: nearly every divisibility proof runs this way.
The library versions, `dvd_mul_right` and `h.mul_right c`, are now in your inventory.

# On paper

Suppose $a \mid b$, so $b = ak$ for some integer $k$. Then $bc = (ak)c = a(kc)$, and $kc$ is an
integer. Hence $a \mid bc$.
-/
