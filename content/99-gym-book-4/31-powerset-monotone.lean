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
id: gym-book-4.powerset-monotone
title: "Bigger sets have bigger power sets"
difficulty: 2
tags: cardinality
needs: cardinality
goal_form: intro h
---
-/

open Cardinal

/-- If $|X| \le |Y|$, then $|\mathcal{P}(X)| \le |\mathcal{P}(Y)|$. (Book, Exercise 10.E.50) -/
theorem book4_powerset_monotone (α β : Type) :
    #α ≤ #β → #(Set α) ≤ #(Set β) := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "An injection $f : X \\to Y$ gives the injection $U \\mapsto f[U]$ on subsets."
  hint (hidden := true) "`#α ≤ #β` unfolds to an embedding: `obtain ⟨f⟩ := h`. Then `mk_le_of_injective` and `Set.image_injective`."
  hint (hidden := true) "Try `obtain ⟨f⟩ := h`."
  obtain ⟨f⟩ := h
  exact mk_le_of_injective (Set.image_injective.mpr f.injective)

/-!
# On paper
Let $f : X \to Y$ be an injection. Define $F : \mathcal{P}(X) \to \mathcal{P}(Y)$ by $F(U) = f[U]$. If $f[U] = f[V]$ and $x \in U$, then $f(x) = f(v)$ for some $v \in V$, so $x = v \in V$ by injectivity; hence $U \subseteq V$, and symmetrically $V \subseteq U$. So $F$ is injective and $|\mathcal{P}(X)| \le |\mathcal{P}(Y)|$. The conclusion always holds.
-/
