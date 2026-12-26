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
id: cardinality.schroeder-bernstein
title: Cantor–Schröder–Bernstein
new_theorems: Function.Embedding.schroeder_bernstein
goal_form: intro hf hg
---

# Intro

Injections `f : α → β` and `g : β → α` give a bijection `α → β`: the
*Cantor–Schröder–Bernstein theorem*, interesting for infinite sets. Its proof traces each element back along `g` and `f`, and
sends it according to where that chain starts.

```
Function.Embedding.schroeder_bernstein (hf : Function.Injective f)
  (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h
```
-/

open Cardinal

/-- Injections $\alpha \to \beta$ and $\beta \to \alpha$ give a bijection $\alpha \to \beta$. -/
theorem cardinality_schroeder_bernstein {α β : Type} (f : α → β) (g : β → α) :
    Function.Injective f → Function.Injective g → ∃ h : α → β, Function.Bijective h := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf hg`."
  intro hf hg
  hint "Apply the theorem to `hf` and `hg`."
  hint (hidden := true) "Try `exact Function.Embedding.schroeder_bernstein hf hg`."
  exact Function.Embedding.schroeder_bernstein hf hg

/-!
# Conclusion

The bijection is not built from `f` and `g` in any simple way. That is the theorem's value:
injections are much easier to find.

# On paper
This is the Cantor–Schröder–Bernstein theorem, applied to the injections $f : \alpha \to \beta$ and $g : \beta \to \alpha$.
-/
