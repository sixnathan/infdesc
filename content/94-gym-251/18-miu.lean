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
id: gym-251.miu
title: The MU puzzle
difficulty: 3
tags: invariants strings inductive-sets
needs: inductive-sets
---

# Intro

`MIU w` says `w` is derivable. `w.count I` is the number of `I`s in `w`.
-/

/-- The three letters of the MU puzzle. -/
inductive Letter | M | I | U
  deriving DecidableEq

open Letter

/-- The strings derivable from `MI` by the four rules. -/
inductive MIU : List Letter → Prop
  | ax : MIU [M, I]
  | r1 (x : List Letter) : MIU (x ++ [I]) → MIU (x ++ [I, U])
  | r2 (x : List Letter) : MIU (M :: x) → MIU (M :: (x ++ x))
  | r3 (x y : List Letter) : MIU (x ++ [I, I, I] ++ y) → MIU (x ++ [U] ++ y)
  | r4 (x y : List Letter) : MIU (x ++ [U, U] ++ y) → MIU (x ++ y)

/-- Strings over $\{M, I, U\}$, starting from $MI$, with the rules: $xI \to xIU$; $Mx \to Mxx$; replace $III$ by $U$; delete $UU$. The string $MU$ cannot be derived. -/
theorem gym_251_miu : ¬ MIU [M, U] := by
  hint (hidden := true) "Count the `I`s. Which rules change that count, and by how much? Look at it modulo $3$."
  hint (hidden := true) "Show `∀ w, MIU w → w.count I % 3 ≠ 0` by induction on the derivation; `simp at ih ⊢` computes the counts, then `omega`."
  hint (hidden := true) "Try `have inv : ∀ w, MIU w → w.count I % 3 ≠ 0 := by`."
  have inv : ∀ w, MIU w → w.count I % 3 ≠ 0 := by
    intro w h
    induction h with
    | ax => decide
    | r1 x _ ih =>
      simp at ih ⊢
      exact ih
    | r2 x _ ih =>
      simp at ih ⊢
      omega
    | r3 x y _ ih =>
      simp at ih ⊢
      omega
    | r4 x y _ ih =>
      simp at ih ⊢
      exact ih
  intro h
  exact inv _ h (by decide)

/-!
# On paper
Let $c(w)$ be the number of $I$s in $w$. We show $3 \nmid c(w)$ for every derivable $w$, by induction on derivations. $c(MI) = 1$. The first and fourth rules leave $c$ unchanged. The second doubles $c$, and if $3 \nmid c$ then $3 \nmid 2c$, as $3$ is prime. The third lowers $c$ by $3$, which keeps the remainder mod $3$. Since $c(MU) = 0$ is divisible by $3$, $MU$ is not derivable.
-/
