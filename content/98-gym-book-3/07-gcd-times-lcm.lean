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
id: gym-book-3.gcd-times-lcm
title: "gcd times lcm"
difficulty: 1
tags: number-theory gcd lcm
disabled_tactics: simp norm_num
---
-/

/-- For all $a, b \in \mathbb{Z}$: $\gcd(a, b) \cdot \operatorname{lcm}(a, b) = |ab|$. (Book, Exercise 7.1.44) -/
theorem book3_gcd_times_lcm (a b : ℤ) : ((Int.gcd a b * Int.lcm a b : ℕ) : ℤ) = |a * b| := by
  hint (hidden := true) "If $d = \\gcd(a, b) > 0$, then $|ab|/d = |a|\\,(|b|/d)$ is a common multiple, and it divides every common multiple."
  hint (hidden := true) "Mathlib's `Int.gcd_mul_lcm` says `Int.gcd a b * Int.lcm a b = a.natAbs * b.natAbs`; `Int.natAbs_mul` and `Int.natCast_natAbs` finish."
  hint (hidden := true) "Try `rw [Int.gcd_mul_lcm, ← Int.natAbs_mul, Int.natCast_natAbs]`."
  rw [Int.gcd_mul_lcm, ← Int.natAbs_mul, Int.natCast_natAbs]

/-!
# On paper
If $a = 0$ or $b = 0$ both sides are $0$. Otherwise let $d = \gcd(a, b) > 0$, $a = da'$, $b = db'$ with
$\gcd(a', b') = 1$, and let $m = |d a' b'|$. It is a common multiple: $m = |a|\,|b'| = |a'|\,|b|$. If $a \mid c$ and
$b \mid c$, write $c = a k = d a' k$; then $d b' \mid d a' k$, so $b' \mid a' k$, and as $a' \perp b'$, $b' \mid k$; thus
$d a' b' \mid c$. So $m = \operatorname{lcm}(a, b)$ and $d \cdot m = |d a' \cdot d b'| = |ab|$.
-/
