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
id: functions.image-mono
title: Images respect subsets
new_theorems: Set.image_mono
disabled_theorems: Set.image_mono
disabled_tactics: simp
goal_form: intro h
---

# Intro

To use `h : b ∈ g '' S`, take out the witness:

```
obtain ⟨a, ha, hab⟩ := h
```

gives `ha : a ∈ S` and `hab : g a = b`. Writing `rfl` in place of `hab` replaces `b` by `g a`
everywhere, so `rintro b ⟨a, ha, rfl⟩` introduces an element of `g '' S` already unpacked.
-/

/-- If $A \subseteq B$ then $f[A] \subseteq f[B]$. -/
theorem functions_image_mono {X Y : Type} (f : X → Y) (A B : Set X) :
    A ⊆ B → f '' A ⊆ f '' B := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "What does `⊆` ask for? What do you know about image elements?"
  hint (hidden := true) "Introduce and unpack at once, with the `rfl` pattern."
  hint (hidden := true) "Try `rintro y ⟨x, hx, rfl⟩`."
  rintro y ⟨x, hx, rfl⟩
  hint "Which witness puts `f x` in `f '' B`?"
  hint (hidden := true) "The witness is `x`, and `h hx : x ∈ B`."
  hint (hidden := true) "Try `exact ⟨x, h hx, rfl⟩`."
  exact ⟨x, h hx, rfl⟩

/-!
# Conclusion

`rintro … rfl` is Lean for “write $y = f(x)$ for some $x \in A$”.

# On paper

Let $y \in f[A]$. Then $y = f(x)$ for some $x \in A$. Since $A \subseteq B$, also $x \in B$, so $y = f(x)$ is the image of an element of $B$, that is, $y \in f[B]$. Since $y$ was arbitrary, $f[A] \subseteq f[B]$.
-/
