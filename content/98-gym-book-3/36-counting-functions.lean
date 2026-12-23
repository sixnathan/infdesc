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
id: gym-book-3.counting-functions
title: "Counting functions"
difficulty: 1
tags: combinatorics functions
disabled_tactics: simp norm_num
---
-/

/-- For finite sets $X$ and $Y$: $|Y^X| = |Y|^{|X|}$. (Book, Exercise 8.1.19) -/
theorem book3_counting_functions (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] :
    Fintype.card (X → Y) = Fintype.card Y ^ Fintype.card X := by
  hint (hidden := true) "Choose $f(x)$ for each of the $|X|$ elements independently, $|Y|$ ways each."
  hint (hidden := true) "Mathlib states this as `Fintype.card_fun`."
  hint (hidden := true) "Try `exact Fintype.card_fun`."
  exact Fintype.card_fun

/-!
# On paper
Induct on $|X|$. If $X$ is empty there is exactly one function (the empty one), and $|Y|^0 = 1$. If $X = X' \cup \{a\}$ with
$a \notin X'$, a function $X \to Y$ is the same as a function $X' \to Y$ together with a value $f(a) \in Y$; by the
multiplication principle there are $|Y|^{|X'|} \cdot |Y| = |Y|^{|X|}$ of them.
-/
