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
id: gym-book-2.up-one-down-two
title: Up one, down two
difficulty: 2
tags: induction integers
needs: induction
goal_form: intro h0 h
---
-/

/-- If $p(0)$, and $p(n)$ implies $p(n+1)$ and $p(n-2)$ for all $n \in \mathbb{Z}$, then $p(n)$ for all $n \in \mathbb{Z}$: $p(k)$ and $p(-k)$ for all $k \in \mathbb{N}$. (Book, Exercise 4.E.35) -/
theorem gym_book2_up_one_down_two (p : ℤ → Prop) :
    p 0 → (∀ n, p n → p (n + 1) ∧ p (n - 2)) → ∀ k : ℕ, p k ∧ p (-k) := by
  hint (hidden := true) "Try `intro h0 h`."
  intro h0 h
  hint (hidden := true) "Going down two and up one goes down one. Then induct on $k$, upwards and downwards from $0$ at once."
  hint (hidden := true) "Try `have down : ∀ n, p n → p (n - 1)`: from `p n` get `p (n - 2)`, then `p (n - 2 + 1)`, and `n - 2 + 1 = n - 1` by `ring`."
  hint (hidden := true) "Then `intro k` and `induction k with ...`. In the step, rewrite `((k + 1 : ℕ) : ℤ)` as `(k : ℤ) + 1` (by `omega`) and `-((k : ℤ) + 1)` as `-(k : ℤ) - 1` (by `ring`)."
  have down : ∀ n, p n → p (n - 1) := by
    intro n hn
    have h2 := (h n hn).2
    have h3 := (h (n - 2) h2).1
    have e : n - 2 + 1 = n - 1 := by ring
    rw [e] at h3
    exact h3
  intro k
  induction k with
  | zero =>
    constructor
    · exact h0
    · have e : -((0 : ℕ) : ℤ) = 0 := by omega
      rw [e]
      exact h0
  | succ k ih =>
    obtain ⟨hk, hk'⟩ := ih
    have e : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    have e' : -((k : ℤ) + 1) = -(k : ℤ) - 1 := by ring
    rw [e, e']
    constructor
    · exact (h k hk).1
    · exact down (-(k : ℤ)) hk'

/-!
# On paper
First, $p(n) \Rightarrow p(n - 1)$: from $p(n)$ we get $p(n-2)$, and then $p((n-2)+1) = p(n-1)$. Now by induction on $k \in \mathbb{N}$, $p(k)$ holds (from $p(0)$ and $p(n) \Rightarrow p(n+1)$) and $p(-k)$ holds (from $p(0)$ and $p(n) \Rightarrow p(n-1)$). Every integer is $k$ or $-k$ for some $k \in \mathbb{N}$.
-/
