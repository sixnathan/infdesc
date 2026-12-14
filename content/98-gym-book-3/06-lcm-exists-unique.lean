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
title: "Least common multiples exist and are unique up to sign"
difficulty: 2
tags: number-theory lcm
---

# Intro
$m$ is *a least common multiple* of $a$ and $b$ if $a \mid m$, $b \mid m$, and $m$ divides every common multiple of $a$ and $b$.
-/

/-- `m` is a least common multiple of `a` and `b` (Definition 7.1.41). -/
def IsLcm (a b m : ℤ) : Prop := a ∣ m ∧ b ∣ m ∧ ∀ c, a ∣ c → b ∣ c → m ∣ c

/-- Any $a, b \in \mathbb{Z}$ have a least common multiple, and if $m, m'$ are least common multiples of $a$ and $b$ then $m = m'$ or $m = -m'$. (Book, Exercise 7.1.42) -/
theorem book3_lcm_exists_unique (a b : ℤ) :
    (∃ m, IsLcm a b m) ∧ ∀ m m', IsLcm a b m → IsLcm a b m' → m = m' ∨ m = -m'  := by
  hint (hidden := true) "For existence, Mathlib's `Int.lcm a b` works. For uniqueness, $m$ and $m'$ are common multiples, so each divides the other."
  hint (hidden := true) "`Int.dvd_lcm_left`, `Int.dvd_lcm_right` and `Int.coe_lcm_dvd` give existence; `Int.natAbs_eq_of_dvd_dvd` and `Int.natAbs_eq_natAbs_iff` give uniqueness."
  hint (hidden := true) "Try `constructor`."
  constructor
  · exact ⟨Int.lcm a b, Int.dvd_lcm_left a b, Int.dvd_lcm_right a b, fun c ha hb => Int.coe_lcm_dvd ha hb⟩
  · rintro m m' ⟨ha, hb, hc⟩ ⟨ha', hb', hc'⟩
    exact Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_of_dvd_dvd (hc m' ha' hb') (hc' m ha hb))

/-!
# On paper
Existence: if $a = 0$ or $b = 0$, $m = 0$ works, since the only common multiple is $0$. Otherwise the
non-negative common multiples include $|ab| > 0$; let $m$ be the least positive one. For a common multiple $c$,
divide: $c = qm + r$, $0 \le r < m$; then $r = c - qm$ is a common multiple, so $r = 0$ by minimality, i.e. $m \mid c$.
Uniqueness: if $m, m'$ are both least common multiples, each is a common multiple, so $m \mid m'$ and $m' \mid m$,
hence $|m| = |m'|$ and $m = \pm m'$.
-/
