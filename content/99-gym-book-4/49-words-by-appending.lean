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
id: gym-book-4.words-by-appending
title: "Words are built by appending letters"
difficulty: 2
tags: inductive-sets induction
needs: inductive-sets
goal_form: intro hnil hsnoc
---

# Intro

Words over an alphabet are lists. The closure part of an inductive definition: a property true of $\varepsilon$ and preserved by $w \mapsto wa$ holds for all words.
-/

/-- Let $P$ be a property of words over $\Sigma$. If $P(\varepsilon)$, and $P(w)$ implies $P(wa)$ for every word $w$ and letter $a$, then $P(w)$ for all words $w$. (Book, Exercise 12.2.13) -/
theorem book4_words_by_appending {α : Type} (P : List α → Prop) :
    P [] → (∀ w a, P w → P (w ++ [a])) → ∀ w, P w := by
  hint (hidden := true) "Try `intro hnil hsnoc`."
  intro hnil hsnoc
  hint (hidden := true) "Lists are built by adding letters at the *front*. Reverse: prove $P(v^{\\mathrm{rev}})$ for every $v$ by ordinary list induction, since $(a :: v)^{\\mathrm{rev}} = v^{\\mathrm{rev}}a$."
  hint (hidden := true) "`List.reverse_cons` and `List.reverse_reverse`."
  hint (hidden := true) "Try `have key : ∀ v : List α, P v.reverse`."
  have key : ∀ v : List α, P v.reverse := by
    intro v
    induction v with
    | nil => exact hnil
    | cons a v ih =>
      rw [List.reverse_cons]
      exact hsnoc _ a ih
  intro w
  rw [← List.reverse_reverse w]
  exact key w.reverse

/-!
# On paper
We prove by induction on the length of a word $v$ that $P$ holds of the reverse $v^{\mathrm{rev}}$. For $v = \varepsilon$, $v^{\mathrm{rev}} = \varepsilon$ and $P(\varepsilon)$ holds. If $v = a v'$ then $v^{\mathrm{rev}} = v'^{\mathrm{rev}} a$; by induction $P(v'^{\mathrm{rev}})$, so $P(v'^{\mathrm{rev}} a)$ by the closure hypothesis. Finally every word $w$ is the reverse of $w^{\mathrm{rev}}$, so $P(w)$.
-/
