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
id: division.division-theorem
title: The division theorem
new_theorems: Nat.div_add_mod Nat.mod_lt Nat.dvd_iff_mod_eq_zero
disabled_theorems: Nat.div_add_mod Nat.mod_lt
blocked_theorems: Nat.mod_add_div Nat.div_add_mod' Nat.mod_add_div'
goal_form: intro hb
---

# Intro

**Division theorem.** If `b > 0`, every natural number `a` is `q * b + r` for some
`q` and some remainder `r < b`.

> The quotient and remainder are also unique. Here you prove existence.
-/

/-- For $b > 0$, every $a \in \mathbb{N}$ can be written as $a = qb + r$ with $r < b$. -/
theorem division_theorem (a b : ℕ) :
    0 < b → ∃ q r, a = q * b + r ∧ r < b := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hb`."
  intro hb
  hint "How do quotient and remainder of `a + 1` follow from `a`?"
  hint (hidden := true) "Induct on `a`. Raise the remainder, or carry into `q`."
  hint (hidden := true) "Try `induction a with | zero => … | succ a ih => …`."
  induction a with
  | zero =>
    hint "Which quotient and remainder give `0`?"
    hint (hidden := true) "Zero is `0 * b + 0`."
    hint (hidden := true) "Try `use 0, 0`, then `constructor`."
    use 0, 0
    constructor
    · ring
    · exact hb
  | succ a ih =>
    hint "What does the induction hypothesis give you?"
    hint (hidden := true) "Try `obtain ⟨q, r, h, hr⟩ := ih`."
    obtain ⟨q, r, h, hr⟩ := ih
    hint "`a + 1 = q * b + (r + 1)`. When is `r + 1` a valid remainder?"
    hint (hidden := true) "Split on whether `r + 1 < b`."
    hint (hidden := true) "Try `by_cases hr' : r + 1 < b`."
    by_cases hr' : r + 1 < b
    · hint "Here `r + 1` is a valid remainder."
      hint (hidden := true) "The remainder grows by one. The quotient stays."
      hint (hidden := true) "Try `use q, r + 1`, then `constructor`, `rw [h]` and `ring`."
      use q, r + 1
      constructor
      · rw [h]
        ring
      · exact hr'
    · hint "Here `r + 1` is too big. What exactly is it?"
      hint (hidden := true) "`r + 1 = b`, so carry one into the quotient."
      hint (hidden := true) "Try `have hrb : r + 1 = b := by omega`, then `use q + 1, 0`."
      have hrb : r + 1 = b := by omega
      use q + 1, 0
      constructor
      · rw [h, ← hrb]
        ring
      · exact hb

/-!
# Conclusion

Lean names the quotient and remainder `a / b` and `a % b`. Divisibility is then
remainder zero: `Nat.dvd_iff_mod_eq_zero : k ∣ n ↔ n % k = 0`.

# On paper

We use induction on $a$. For $a = 0$, take $q = r = 0$: then $0 = 0 \cdot b + 0$ and $0 < b$.

Now suppose $a = qb + r$ with $r < b$; we find a quotient and remainder for $a + 1$. Note
$a + 1 = qb + (r + 1)$. If $r + 1 < b$, then $q$ and $r + 1$ work. Otherwise $r + 1 \ge b$, and
since $r < b$ this forces $r + 1 = b$. Then $a + 1 = qb + b = (q + 1)b + 0$ with $0 < b$, so
$q + 1$ and $0$ work. This completes the induction.
-/
