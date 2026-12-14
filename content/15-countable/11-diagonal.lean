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

The book's diagonal argument is about binary sequences, functions `ℕ → Bool`. A list of them is
`f : ℕ → (ℕ → Bool)`. `!b` swaps `true` and `false`, and equal functions agree at every input:

```
congrFun : f = g → ∀ x, f x = g x
```

`simp` knows that `!b = b` is impossible.
-/

/-- There is no surjection from $\mathbb{N}$ onto the set of binary sequences. -/
theorem countable_diagonal (f : ℕ → (ℕ → Bool)) : ¬ Function.Surjective f := by
  hint "Assume `f` is surjective and look for a sequence it misses."
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint "Build a sequence that differs from every `f n`. Where?"
  hint (hidden := true) "Flip the diagonal: `fun k => !(f k k)`."
  hint (hidden := true) "Try `obtain ⟨n, hn⟩ := hf (fun k => !(f k k))`."
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  hint "`hn` is an equation of functions. Evaluate it at a well-chosen input."
  hint (hidden := true) "Try `have h := congrFun hn n`."
  have h := congrFun hn n
  hint (hidden := true) "`h` is impossible for a boolean. Try `simp at h`."
  simp at h

/-!
# On paper
Suppose for contradiction that $f$ is surjective, where $f(n)$ is a binary sequence for each $n$. Define the sequence $t$ by $t(k) = 1 - f(k)(k)$, flipping the diagonal. By surjectivity $t = f(n)$ for some $n$. Evaluating at position $n$ gives $f(n)(n) = t(n) = 1 - f(n)(n)$, which is impossible for a bit. Hence $f$ is not surjective.
-/
