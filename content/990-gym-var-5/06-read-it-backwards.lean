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
id: gym-var-5.read-it-backwards
title: "Read it backwards"
difficulty: 3
tags: strings images
family: There is, inside there is
needs: inductive-sets functions
---
# Intro
Words are lists. `joined L M` is $LM$.
-/

/-- All words made of a word of `L` followed by a word of `M`. -/
def joined {X : Type} (L M : Set (List X)) : Set (List X) := {w | ∃ u ∈ L, ∃ v ∈ M, u ++ v = w}

/-- For sets $L$ and $M$ of words let $LM$ be the set of all words $uv$ with $u \in L$ and $v \in M$, and let $L^R$ be the set of the words of $L$, read backwards. Then $(LM)^R = M^R L^R$. -/
theorem var5_read_it_backwards {X : Type} (L M : Set (List X)) :
    List.reverse '' joined L M = joined (List.reverse '' M) (List.reverse '' L) := by
  hint (hidden := true) "Take one word on the left. It comes from a word of $LM$, which comes from two words. What are the two words on the right?"
  hint (hidden := true) "`List.reverse_append : (u ++ v).reverse = v.reverse ++ u.reverse`."
  hint (hidden := true) "Try `ext w`, `constructor`, `rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩`. For the other direction, `rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩`."
  ext w
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨v.reverse, ⟨v, hv, rfl⟩, u.reverse, ⟨u, hu, rfl⟩, List.reverse_append.symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, List.reverse_append⟩

/-!
# Conclusion
Three images at once. Once every "there is" is opened, what remains is one equation between words.

# On paper
Let $w \in (LM)^R$. Then $w$ is $uv$ read backwards, with $u \in L$ and $v \in M$. That is $v^R u^R$, with $v^R \in M^R$ and $u^R \in L^R$. Conversely a word of $M^R L^R$ is $v^R u^R = (uv)^R$ with $u \in L$, $v \in M$.
-/
