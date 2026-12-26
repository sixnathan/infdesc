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
id: gym-counting.binary-uncountable
title: Binary sequences are uncountable
difficulty: 2
tags: countability diagonal
needs: countable
---
-/

/-- The set $\{0,1\}^{\mathbb{N}}$ of binary sequences is not countable. -/
theorem gym_binary_uncountable : ¬ Countable (ℕ → Bool) := by
  hint (hidden := true) "A nonempty countable type is the image of a surjection from $\\mathbb{N}$ (`exists_surjective_nat`). Then flip the diagonal."
  hint (hidden := true) "With `f` surjective, find `n` with `f n = fun k => !(f k k)` and evaluate at `n`; `simp` knows `!b = b` is false."
  hint (hidden := true) "Try `intro h`, then `obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)`."
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have h := congrFun hn n
  simp at h

/-!
# On paper
Suppose the binary sequences were countable. They are nonempty, so there is a surjection
$f : \mathbb{N} \to \{0,1\}^{\mathbb{N}}$. Let $g(k) = 1 - f(k)(k)$. Then $g = f(n)$ for some $n$,
so $f(n)(n) = g(n) = 1 - f(n)(n)$, impossible for a value in $\{0, 1\}$.
-/
