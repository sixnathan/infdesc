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
id: cardinality.antisymm
title: Injections both ways
goal_form: intro hf hg
---

# Intro

To prove $|X| = |Y|$, find an
injection $X \to Y$ and an injection $Y \to X$.

For cardinals this says `≤` is *antisymmetric*.
-/

open Cardinal

/-- Injections in both directions give equal cardinalities. -/
theorem cardinality_antisymm {α β : Type} (f : α → β) (g : β → α) :
    Function.Injective f → Function.Injective g → #α = #β := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf hg`."
  intro hf hg
  hint "Which theorem turns injections both ways into a bijection?"
  hint (hidden := true) "Unpack the existence statement with `obtain`."
  hint (hidden := true) "Try `obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein hf hg`."
  obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein hf hg
  hint "A bijection gives equal cardinalities, as in level 2."
  hint (hidden := true) "Try `exact Cardinal.mk_congr (Equiv.ofBijective h hh)`."
  exact Cardinal.mk_congr (Equiv.ofBijective h hh)

/-!
# Conclusion

Mathlib proves that `≤` on cardinals is antisymmetric with exactly this argument.

# On paper
By the Cantor–Schröder–Bernstein theorem, the injections $f : \alpha \to \beta$ and $g : \beta \to \alpha$ give a bijection $h : \alpha \to \beta$. Hence $|\alpha| = |\beta|$ by definition.
-/
