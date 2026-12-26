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
id: gym-book-3.lcm-exists-unique
title: "Least common multiples exist and are unique"
difficulty: 1
tags: lcm number-theory
needs: division
---
-/

/-- `m` is a least common multiple of `a` and `b` (Definition 7.1.41). -/
def IsLcm (a b m : ℕ) : Prop := a ∣ m ∧ b ∣ m ∧ ∀ c, a ∣ c → b ∣ c → m ∣ c

/-- Call $m$ *a least common multiple* of $a$ and $b$ if $a \mid m$, $b \mid m$, and $m$ divides every common multiple of $a$ and $b$. Any $a, b \in \mathbb{N}$ have a least common multiple, and if $m, m'$ are least common multiples of $a$ and $b$ then $m = m'$. (Book, Exercise 7.1.42, for natural numbers) -/
theorem book3_lcm_exists_unique (a b : ℕ) :
    (∃ m, IsLcm a b m) ∧ ∀ m m', IsLcm a b m → IsLcm a b m' → m = m' := by
  hint (hidden := true) "For existence, which number from the story is a common multiple dividing all others? For uniqueness, $m$ and $m'$ are common multiples, so each divides the other."
  hint (hidden := true) "`Nat.dvd_lcm_left`, `Nat.dvd_lcm_right` and `Nat.lcm_dvd` give existence; `dvd_antisymm` gives uniqueness."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint (hidden := true) "Try `exact ⟨Nat.lcm a b, Nat.dvd_lcm_left a b, Nat.dvd_lcm_right a b, fun c ha hb => Nat.lcm_dvd ha hb⟩`."
    exact ⟨Nat.lcm a b, Nat.dvd_lcm_left a b, Nat.dvd_lcm_right a b, fun c ha hb => Nat.lcm_dvd ha hb⟩
  · hint (hidden := true) "Try `rintro m m' ⟨ha, hb, hc⟩ ⟨ha', hb', hc'⟩`, then `exact dvd_antisymm (hc m' ha' hb') (hc' m ha hb)`."
    rintro m m' ⟨ha, hb, hc⟩ ⟨ha', hb', hc'⟩
    exact dvd_antisymm (hc m' ha' hb') (hc' m ha hb)

/-!
# On paper
Existence: if $a = 0$ or $b = 0$, $m = 0$ works, since the only common multiple is $0$. Otherwise the
common multiples include $ab > 0$; let $m$ be the least positive one. For a common multiple $c$,
divide: $c = qm + r$, $0 \le r < m$; then $r = c - qm$ is a common multiple, so $r = 0$ by minimality, i.e. $m \mid c$.
Uniqueness: if $m, m'$ are both least common multiples, each is a common multiple, so $m \mid m'$ and $m' \mid m$,
hence $m = m'$.
-/
