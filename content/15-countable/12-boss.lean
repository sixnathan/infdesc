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
id: countable.boss
title: "Boss: Cantor's theorem"
disabled_theorems: Function.cantor_surjective
---

# Intro

Now prove the theorem you have been borrowing. `Function.cantor_surjective` is locked here.
-/

/-- **Cantor's theorem.** No function $f : \alpha \to \mathcal{P}(\alpha)$ is surjective. -/
theorem countable_boss {α : Type} (f : α → Set α) : ¬ Function.Surjective f := by
  hint "Mimic the diagonal argument: find a subset that `f` misses."
  hint (hidden := true) "Flip the diagonal: `{x | x ∉ f x}`."
  hint (hidden := true) "Try `intro hf`, then `obtain ⟨a, ha⟩ := hf {x | x ∉ f x}`."
  intro hf
  obtain ⟨a, ha⟩ := hf {x | x ∉ f x}
  hint "Ask the diagonal question about `a`."
  hint (hidden := true) "Is `a ∈ f a`? Split into cases."
  hint (hidden := true) "Try `by_cases h : a ∈ f a`."
  by_cases h : a ∈ f a
  · hint "`f a` is the diagonal set. What does `h` say then?"
    hint (hidden := true) "Keep a copy of `h` and rewrite it with `ha`."
    hint (hidden := true) "Try `have h' := h`, then `rw [ha] at h'`."
    have h' := h
    rw [ha] at h'
    hint "`h' : a ∈ {x | x ∉ f x}` means `a ∉ f a`."
    hint (hidden := true) "That contradicts `h`. Try `exact h' h`."
    exact h' h
  · hint "Contradict `h` by showing `a ∈ f a` after all."
    hint (hidden := true) "Try `apply h`."
    apply h
    hint "`f a` is a set you know another name for."
    hint (hidden := true) "Try `rw [ha]`, then `exact h`."
    rw [ha]
    exact h

/-!
# Conclusion

Every set is strictly smaller than its power set. Applied again and again, this gives an endless
ascent of ever bigger infinities.

# On paper
Suppose for contradiction that $f : \alpha \to \mathcal{P}(\alpha)$ is surjective. Let $D = \{x \in \alpha : x \notin f(x)\}$. Then $D = f(a)$ for some $a \in \alpha$. Consider whether $a \in f(a)$. If $a \in f(a)$, then $a \in D$ since $f(a) = D$, so $a \notin f(a)$ by definition of $D$: a contradiction. If $a \notin f(a)$, then $a \in D$ by definition of $D$, that is, $a \in f(a)$: again a contradiction. Hence $f$ is not surjective.
-/
