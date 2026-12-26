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
id: gym-var-3.seven-and-ten
title: Seven numbers and ten
difficulty: 2
tags: pigeonhole divisibility
family: The pigeonhole principle
needs: counting
goal_form: intro hs
---
-/

/-- Among any seven different natural numbers there are two, $x \ne y$, with the same last digit or with a sum divisible by $10$. (Inspired by MIT 18.A34.) -/
theorem var3_seven_and_ten (s : Finset ℕ) :
    s.card = 7 → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ (x % 10 = y % 10 ∨ 10 ∣ x + y) := by
  hint (hidden := true) "Try `intro hs`."
  intro hs
  hint (hidden := true) "Ten last digits are too many for seven numbers. Which digits can safely share a hole?"
  hint (hidden := true) "Put the digits $r$ and $10 - r$ in the same hole: the holes are $\\{0\\}, \\{1,9\\}, \\{2,8\\}, \\{3,7\\}, \\{4,6\\}, \\{5\\}$, only six of them."
  hint (hidden := true) "The hole of `x` is `min (x % 10) (10 - x % 10)`, a number in `Finset.range 6`. `omega` can do the remainders."
  hint (hidden := true) "Try `have hcard : (Finset.range 6).card < s.card`, then `have hmaps : Set.MapsTo (fun x => min (x % 10) (10 - x % 10)) s (Finset.range 6)`."
  have hcard : (Finset.range 6).card < s.card := by
    rw [Finset.card_range, hs]
    norm_num
  have hmaps : Set.MapsTo (fun x => min (x % 10) (10 - x % 10)) s (Finset.range 6) := by
    intro x hx
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  hint (hidden := true) "Try `obtain ⟨x, hx, y, hy, hxy, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps`, then `omega` decides which case holds."
  obtain ⟨x, hx, y, hy, hxy, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  exact ⟨x, hx, y, hy, hxy, by omega⟩

/-!
# Conclusion
The starting point: seven objects, six holes. The only choice was which last digits to put together, and the conclusion ("same digit or sum") told you.

# On paper
Let $r(x) \in \{0, \ldots, 9\}$ be the last digit of $x$, the remainder of $x$ on division by $10$, and sort the seven numbers into the six holes
$$\{0\},\ \{1, 9\},\ \{2, 8\},\ \{3, 7\},\ \{4, 6\},\ \{5\}$$
according to the hole containing $r(x)$. Every possible digit lies in exactly one hole. Since $7 > 6$, two different numbers $x \ne y$ fall in the same hole. Two digits in the same hole are either equal or add up to $10$.

If $r(x) = r(y)$, then $x$ and $y$ have the same last digit. If $r(x) + r(y) = 10$, then $x + y \equiv r(x) + r(y) = 10 \equiv 0 \pmod{10}$, so $10 \mid x + y$. In both cases $x$ and $y$ are as required.
-/
