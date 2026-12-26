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
id: sets.simp-only
title: Rewriting many times at once
new_tactics: simp
disabled_tactics: tauto
goal_form: intro h
---

# Intro

Unfolding the same definition again and again with `rw` is tedious. The *simplifier* rewrites
with the lemmas you list, as often as it can:

```
simp only [lemma₁, lemma₂]
```

Add `at h' ⊢` to include a hypothesis `h'`. Unlike `rw`, it rewrites under binders like `∀ x,`, and
doesn't fail when a lemma is used zero or many times.
-/

/-- If $\{x \mid P(x)\} \subseteq \{x \mid Q(x)\}$, then every $x$ with $P(x)$ also has $Q(x)$. -/
theorem sets_simp_only {α : Type} (P Q : α → Prop) :
    {x | P x} ⊆ {x | Q x} → ∀ x, P x → Q x := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Take `x` and the assumption `P x`."
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "What would you need to feed `h`?"
  hint (hidden := true) "Build `x ∈ {x | P x}` with `have` and `simp only`."
  hint (hidden := true) "Try `have hx' : x ∈ {x | P x} := by simp only [Set.mem_ofPred_eq]; exact hx`."
  have hx' : x ∈ {x | P x} := by
    simp only [Set.mem_ofPred_eq]
    exact hx
  hint "Feed `hx'` to `h`. What do you get?"
  hint (hidden := true) "Try `have hq := h hx'`, then `simp only [Set.mem_ofPred_eq] at hq`."
  have hq := h hx'
  simp only [Set.mem_ofPred_eq] at hq
  hint "Compare `hq` with the goal."
  hint (hidden := true) "Try `exact hq`."
  exact hq

/-!
# Conclusion

This is the converse of “Subsets from implications”: containment of set-builder sets is
implication between their properties.

# On paper
Suppose $\{x \mid P(x)\} \subseteq \{x \mid Q(x)\}$, and let $x$ be such that $P(x)$ holds. Then $x \in \{x \mid P(x)\}$ by definition of the set, so by the containment $x \in \{x \mid Q(x)\}$, which means $Q(x)$ holds. Hence $P(x) \Rightarrow Q(x)$ for all $x$.
-/
