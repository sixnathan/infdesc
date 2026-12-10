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
---

# Intro

Unfolding the same definition again and again with `rw` is tedious. The *simplifier* rewrites
with a list of lemmas as often as it can, everywhere in the goal:

    simp only [Set.mem_ofPred_eq]

unfolds every set-builder membership in one go. Add `at h` to work on a hypothesis instead, or
`at h ⊢` for both.

Unlike `rw`, `simp only` can also rewrite under binders such as `∀ x,` and `fun x ↦`, and it
doesn't fail when a lemma is used zero times or many times.
-/

/-- If $\{x \mid P(x)\} \subseteq \{x \mid Q(x)\}$, then every $x$ with $P(x)$ also has $Q(x)$. -/
theorem sets_simp_only {α : Type} (P Q : α → Prop) (h : {x | P x} ⊆ {x | Q x}) :
    ∀ x, P x → Q x := by
  hint "Take `x` and the assumption `P x`."
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "`h` turns membership of `{x | P x}` into membership of `{x | Q x}`. What would you need to
    feed it?"
  hint (hidden := true) "`h` needs a proof of `x ∈ {x | P x}`. Produce one with `have`, unfolding the
    membership with `simp only [Set.mem_ofPred_eq]`."
  hint (hidden := true) "Try `have hx' : x ∈ {x | P x} := by simp only [Set.mem_ofPred_eq]; exact hx`."
  have hx' : x ∈ {x | P x} := by
    simp only [Set.mem_ofPred_eq]
    exact hx
  hint "Now feed `hx'` to `h`. What do you get?"
  hint (hidden := true) "`h hx'` is a proof that `x ∈ {x | Q x}`. Name it with `have`, then unfold it
    with `simp only [Set.mem_ofPred_eq] at ...`."
  have hq := h hx'
  simp only [Set.mem_ofPred_eq] at hq
  hint "Compare `hq` with the goal."
  hint (hidden := true) "`exact hq`."
  exact hq

/-!
# Conclusion

This is the converse of the level "Subsets from implications": containment of set-builder sets
is the same as implication between their properties.

`simp only [lemmas]` uses exactly the lemmas you list. In the next level you meet plain `simp`.
-/
