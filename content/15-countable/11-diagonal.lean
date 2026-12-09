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
`ℕ → Bool`. Suppose `f` lists them all: `f 0, f 1, f 2, …`. Build a new sequence `d` by flipping
the diagonal:

    d k = !(f k k)        -- `!` swaps `true` and `false`

Then `d` differs from `f n` at position `n`, for every `n`, so `d` is missing from the list.

In Lean: if `f n = d`, then the two functions agree at the input `n`:

    congrFun : f = g → ∀ x, f x = g x

and evaluating gives `f n n = !(f n n)`, which `simp` recognises as impossible.
-/

/-- There is no surjection from $\mathbb{N}$ onto the set of binary sequences. -/
theorem countable_diagonal (f : ℕ → (ℕ → Bool)) : ¬ Function.Surjective f := by
  hint "Assume `f` is surjective: `intro hf`."
  intro hf
  hint "Some `n` is sent to the flipped diagonal:
    `obtain ⟨n, hn⟩ := hf (fun k => !(f k k))`."
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  hint "Evaluate both sides of `hn` at `n`: `have h := congrFun hn n`."
  have h := congrFun hn n
  hint (hidden := true) "`h` says `!(f n n) = f n n`, impossible for a boolean. `simp at h`
    turns it into `False` and closes the goal."
  simp at h

/-!
# Conclusion

This is Cantor's diagonal argument: no list of binary sequences contains them all.
-/
