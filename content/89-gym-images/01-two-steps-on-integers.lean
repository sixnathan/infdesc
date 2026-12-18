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
id: gym-images.two-steps-on-integers
title: "Two steps on the integers"
difficulty: 1
tags: functions images composition divisibility
---
-/

/-- Let $f(n) = 2n$ and $g(n) = n + 3$ on $\mathbb{Z}$. Then $(g \circ f)[\{n : 3 \mid n\}] = \{m : m \equiv 3 \pmod 6\}$. -/
theorem gym_images_two_steps_on_integers :
    ((fun n : ℤ ↦ n + 3) ∘ (fun n ↦ 2 * n)) '' {n | 3 ∣ n} = {m | m % 6 = 3} := by
  hint (hidden := true) "An element of the left side comes with a multiple of $3$. For the other inclusion you must produce that multiple from $m$."
  hint (hidden := true) "If $m = 6q + 3$, the witness is $3q$."
  hint (hidden := true) "Try `ext m`, then `constructor` and `rintro ⟨n, ⟨k, hk⟩, hm⟩`."
  ext m
  constructor
  · rintro ⟨n, ⟨k, hk⟩, hm⟩
    have hm' : 2 * n + 3 = m := hm
    show m % 6 = 3
    omega
  · intro hm
    have hm' : m % 6 = 3 := hm
    have e : 2 * (3 * (m / 6)) + 3 = m := by omega
    exact ⟨3 * (m / 6), ⟨m / 6, rfl⟩, e⟩

/-!
# Conclusion
One inclusion follows a point forwards; the other has to find a point that lands on $m$.

# On paper
($\subseteq$) Let $n = 3k$. Then $g(f(n)) = 6k + 3$, which leaves remainder $3$ modulo $6$.

($\supseteq$) Let $m = 6q + 3$. Then $3q$ is a multiple of $3$ and $g(f(3q)) = 6q + 3 = m$.
-/
