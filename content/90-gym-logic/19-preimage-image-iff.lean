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
id: gym-logic.preimage-image-iff
title: When preimage undoes image
difficulty: 3
tags: functions images injective
needs: injections
---
-/

/-- $f^{-1}[f[A]] = A$ for every $A \subseteq X$ if and only if $f : X \to Y$ is injective. -/
theorem gym_preimage_image_iff {X Y : Type} (f : X → Y) :
    (∀ A : Set X, f ⁻¹' (f '' A) = A) ↔ Function.Injective f := by
  hint (hidden := true) "($\\Rightarrow$) Given $f(a) = f(b)$, apply the hypothesis to $A = \\{a\\}$: then $b \\in f^{-1}[f[\\{a\\}]]$. ($\\Leftarrow$) Only $\\subseteq$ needs injectivity."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h a b hab
    hint (hidden := true) "For ($\\Rightarrow$), state `have hb : b ∈ f ⁻¹' (f '' {a}) := ⟨a, Set.mem_singleton a, hab⟩`."
    have hb : b ∈ f ⁻¹' (f '' {a}) := ⟨a, Set.mem_singleton a, hab⟩
    rw [h {a}] at hb
    exact (Set.mem_singleton_iff.mp hb).symm
  · intro hf A
    ext x
    constructor
    · rintro ⟨a, ha, hfa⟩
      rw [← hf hfa]
      exact ha
    · intro hx
      exact ⟨x, hx, rfl⟩

/-!
# On paper
($\Rightarrow$) Suppose $f(a) = f(b)$. Then $f(b) = f(a) \in f[\{a\}]$, so
$b \in f^{-1}[f[\{a\}]] = \{a\}$, i.e. $a = b$.

($\Leftarrow$) Suppose $f$ is injective and let $A \subseteq X$. Always $A \subseteq f^{-1}[f[A]]$,
since $x \in A$ gives $f(x) \in f[A]$. Conversely, if $f(x) \in f[A]$, then $f(x) = f(a)$ for some
$a \in A$, so $x = a \in A$ by injectivity.
-/
