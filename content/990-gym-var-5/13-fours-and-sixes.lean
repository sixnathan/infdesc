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
id: gym-var-5.fours-and-sixes
title: "Fours and sixes"
difficulty: 1
tags: divisibility lcm sets
family: One witness for both
needs: sets numbers
---
-/

/-- $\{4a : a \in \mathbb{Z}\} \cap \{6b : b \in \mathbb{Z}\} = \{12k : k \in \mathbb{Z}\}$. -/
theorem var5_fours_and_sixes : {n : ℤ | ∃ a, n = 4 * a} ∩ {n | ∃ b, n = 6 * b} = {n | ∃ k, n = 12 * k} := by
  hint (hidden := true) "An element of the left side comes with two different numbers $a$ and $b$. You have to find one $k$."
  hint (hidden := true) "$k = n / 12$. `omega` can check it from $n = 4a$ and $n = 6b$."
  hint (hidden := true) "Try `ext n`, `constructor`, `rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩`."
  ext n
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨n / 12, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨3 * k, by omega⟩, ⟨2 * k, by omega⟩⟩

/-!
# Conclusion
Two witnesses for two statements do not combine by themselves. Here some arithmetic makes one out of them.

# On paper
($\subseteq$) Let $n = 4a = 6b$. Then $2a = 3b$, so $b$ is even, $b = 2k$, and $n = 12k$.

($\supseteq$) $12k = 4 \cdot 3k = 6 \cdot 2k$.
-/
