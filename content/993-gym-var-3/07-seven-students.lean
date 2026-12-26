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
id: gym-var-3.seven-students
title: Seven students, five problems
difficulty: 2
tags: double-counting counting
family: Counting in two ways
needs: counting series
goal_form: intro h
---
-/

/-- Seven students sit an exam with five problems, and each student solves exactly three of them. Then some problem is solved by at least five students. (`S i j` means that student $i$ solves problem $j$.) -/
theorem var3_seven_students (S : Fin 7 → Fin 5 → Prop) [∀ i j, Decidable (S i j)] :
    (∀ i, (Finset.univ.filter (fun j => S i j)).card = 3) → ∃ j, 5 ≤ (Finset.univ.filter (fun i => S i j)).card := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Library facts you may need: `Finset.card_filter p s : (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0` and `Finset.sum_comm : ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y`."
  hint (hidden := true) "How many correct solutions are handed in altogether? Who could count them?"
  hint (hidden := true) "Counted by student there are $7 \\cdot 3 = 21$ solutions. If every problem had at most four solvers, counting by problem would give at most $20$ (`Finset.sum_le_sum`)."
  hint (hidden := true) "Try `by_contra hno` and then `push Not at hno`."
  by_contra hno
  push Not at hno
  hint (hidden := true) "Try `have hswap : ∑ i, (Finset.univ.filter (fun j => S i j)).card = ∑ j, (Finset.univ.filter (fun i => S i j)).card`: rewrite both counts with `Finset.card_filter`, then swap."
  have hswap : ∑ i, (Finset.univ.filter (fun j => S i j)).card
      = ∑ j, (Finset.univ.filter (fun i => S i j)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hrows : ∑ i, (Finset.univ.filter (fun j => S i j)).card = 21 := by
    simp [h]
  have hcols : ∑ j, (Finset.univ.filter (fun i => S i j)).card ≤ ∑ _j : Fin 5, 4 :=
    Finset.sum_le_sum (fun j _ => Nat.le_of_lt_succ (hno j))
  simp at hcols
  omega

/-!
# Conclusion
The basic pattern: count the marks in a table once by rows and once by columns. Both totals count the same marks, so they must agree.

# On paper
Count the pairs $(i, j)$ such that student $i$ solved problem $j$; let $N$ be their number.

By student: each of the $7$ students occurs in exactly $3$ pairs, so $N = 7 \cdot 3 = 21$.

By problem: let $c_j$ be the number of students who solved problem $j$. Then $N = c_0 + c_1 + c_2 + c_3 + c_4$.

Suppose that no problem was solved by at least five students. Then $c_j \le 4$ for each $j$, and $N \le 5 \cdot 4 = 20$. This contradicts $N = 21$. Hence $c_j \ge 5$ for some $j$.
-/
