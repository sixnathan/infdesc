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
id: countable.diagonal
title: The diagonal argument
new_theorems: congrFun
---

# Intro

The book's version of the diagonal argument is about infinite binary sequences, functions
`ℕ → Bool`. A list of them is a function `f : ℕ → (ℕ → Bool)`: `f 0, f 1, f 2, …`. Show that no
such list contains every sequence.

Some notation: `!b` swaps `true` and `false`, and `fun k => …` builds a sequence. If two
functions are equal, they agree at every input:

    congrFun : f = g → ∀ x, f x = g x

`simp` knows that `!b = b` is impossible for a boolean `b`.
-/

/-- There is no surjection from $\mathbb{N}$ onto the set of binary sequences. -/
theorem countable_diagonal (f : ℕ → (ℕ → Bool)) : ¬ Function.Surjective f := by
  hint "Assume `f` is surjective and look for a sequence it misses."
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint "Build a sequence that differs from `f n` somewhere, for every `n`. Where could it differ
    from `f n`?"
  hint (hidden := true) "Flip the diagonal: the sequence `fun k => !(f k k)` differs from `f n` at
    position `n`. Since `f` is surjective, some `n` is sent to it."
  hint (hidden := true) "Try `obtain ⟨n, hn⟩ := hf (fun k => !(f k k))`."
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  hint "`hn` is an equation of functions. Evaluate it at a well-chosen input."
  hint (hidden := true) "Try `have h := congrFun hn n`."
  have h := congrFun hn n
  hint (hidden := true) "`h` says `!(f n n) = f n n`, impossible for a boolean. `simp at h`
    turns it into `False` and closes the goal."
  simp at h

/-!
# Conclusion

This is Cantor's diagonal argument: no list of binary sequences contains them all.
-/
