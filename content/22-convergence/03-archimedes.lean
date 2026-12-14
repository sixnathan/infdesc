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
id: convergence.archimedes
title: The Archimedean property
new_theorems: exists_nat_gt Nat.cast_le
---

# Intro

**Archimedean property.** Every real number `x` is exceeded by some natural number.

```
obtain ⟨N, hN⟩ := exists_nat_gt x
```

gives `hN : x < N`, with `N` silently *cast* to `ℝ` (shown `↑N`). `Nat.cast_le.mpr h` moves
`h : m ≤ n` from `ℕ` to `ℝ`.

Type `\<` `\>` for ⟨ ⟩.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- For every real $ε$ there is $N$ such that $n > \frac{1}{ε}$ for all $n \ge N$. -/
theorem convergence_archimedes (ε : ℝ) : ∃ N : ℕ, ∀ n ≥ N, 1 / ε < n := by
  hint "Which natural number `N` is bigger than `1 / ε`?"
  hint (hidden := true) "Try `obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)`."
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  hint "Is this `N` good enough?"
  hint (hidden := true) "Try `use N`, then `intro n hn`."
  use N
  intro n hn
  hint "`{hN}` lives in `ℝ`, but `{hn}` lives in `ℕ`."
  hint (hidden := true) "Move `{hn}` to `ℝ` with `Nat.cast_le`."
  hint (hidden := true) "Try `have h : (N : ℝ) ≤ n := Nat.cast_le.mpr {hn}`."
  have h : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  hint "The goal follows from two inequalities you have."
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

`ε` did not need to be positive here: in Lean, `1 / 0 = 0`. Positivity matters next, when
$\frac1ε < n$ becomes $\frac1n < ε$.

# On paper
By the Archimedean property there is a natural number $N$ with $N > \frac1\varepsilon$. Then for every natural number $n \ge N$ we have $\frac1\varepsilon < N \le n$, so $\frac1\varepsilon < n$, as required.
-/
