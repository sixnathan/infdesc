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
id: gym-book-3.trinomial-divisibility
title: "a!·b!·c! divides (a+b+c)!"
difficulty: 1
tags: binomial combinatorics factorial
needs: counting
goal_form: intro hfact
---
-/

open Nat

/-- Suppose $\binom{i+j}{i} \cdot i! \cdot j! = (i+j)!$ for all $i, j \in \mathbb{N}$. Then for $a, b, c \in \mathbb{N}$, $(a + b + c)!$ is divisible by $a! \cdot b! \cdot c!$. (Book, Exercise 8.1.46) -/
theorem book3_trinomial_divisibility (a b c : ℕ) :
    (∀ i j : ℕ, (i + j).choose i * (i ! * j !) = (i + j)!) → a ! * b ! * c ! ∣ (a + b + c)! := by
  hint (hidden := true) "Try `intro hfact`."
  intro hfact
  hint (hidden := true) "Use `hfact` twice: split $(a + b + c)!$ into $(a + b)!$ and $c!$, then $(a + b)!$ into $a!$ and $b!$."
  hint (hidden := true) "Try `rw [← hfact (a + b) c, ← hfact a b]`."
  rw [← hfact (a + b) c, ← hfact a b]
  hint (hidden := true) "The quotient is $\\binom{a+b+c}{a+b}\\binom{a+b}{a}$. Try `use (a + b + c).choose (a + b) * (a + b).choose a`, then `ring`."
  use (a + b + c).choose (a + b) * (a + b).choose a
  ring

/-!
# On paper
By the hypothesis with $i = a + b$ and $j = c$, and then with $i = a$ and $j = b$,
$(a+b+c)! = \binom{a+b+c}{a+b}\,(a+b)!\,c! = \binom{a+b+c}{a+b}\binom{a+b}{a}\,a!\,b!\,c!$.
So $a!\,b!\,c! \mid (a+b+c)!$, with quotient $\binom{a+b+c}{a+b}\binom{a+b}{a}$, the number of ways to split $a + b + c$ items into
groups of sizes $a$, $b$ and $c$.
-/
