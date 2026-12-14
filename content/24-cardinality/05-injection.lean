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
id: cardinality.injection
title: Injections compare cardinals
new_theorems: Cardinal.mk_le_of_injective
disabled_tactics: simp norm_num
blocked_theorems: Cardinal.mk_int
---

# Intro

**Book.** §10.1.8: to prove $|X| \le |Y|$, find an injection $X \to Y$. In Mathlib:

```
Cardinal.mk_le_of_injective (hf : Function.Injective f) : #α ≤ #β
```

Name the function when applying it, as in `apply Cardinal.mk_le_of_injective (f := g)`.
-/

open Cardinal

/-- $|\mathbb{N}| \le |\mathbb{Z}|$. -/
theorem cardinality_injection : #ℕ ≤ #ℤ := by
  hint "Which obvious function `ℕ → ℤ` is injective?"
  hint (hidden := true) "The inclusion `n ↦ (n : ℤ)`, named with `(f := …)`."
  hint (hidden := true) "Try `apply Cardinal.mk_le_of_injective (f := fun n : ℕ => (n : ℤ))`."
  apply Cardinal.mk_le_of_injective (f := fun n : ℕ => (n : ℤ))
  hint "Injectivity: take two inputs with the same image."
  hint (hidden := true) "Try `intro a b h`."
  intro a b h
  hint (hidden := true) "Try `dsimp at h`, then `exact_mod_cast h`."
  dsimp at h
  exact_mod_cast h

/-!
# Conclusion

`dsimp` evaluated `(fun n => ↑n) a` to `↑a`, so the cast tactic could see it.

# On paper
Let $f : \mathbb{N} \to \mathbb{Z}$ send each natural number $n$ to $n$ regarded as an integer. If $f(a) = f(b)$ then $a = b$ as integers, hence as natural numbers, so $f$ is injective. Therefore $|\mathbb{N}| \le |\mathbb{Z}|$.
-/
