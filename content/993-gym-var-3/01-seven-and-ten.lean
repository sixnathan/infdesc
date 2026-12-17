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
title: Seven integers and ten
difficulty: 2
tags: pigeonhole modular
family: The pigeonhole principle
---
-/

/-- Among any seven integers $a_0, \ldots, a_6$ there are two, $a_i$ and $a_j$ with $i \ne j$, whose difference or whose sum is divisible by $10$. (Inspired by MIT 18.A34.) -/
theorem var3_seven_and_ten (a : Fin 7 → ℤ) :
    ∃ i j, i ≠ j ∧ (10 ∣ a i - a j ∨ 10 ∣ a i + a j) := by
  hint (hidden := true) "Ten last digits are too many for seven integers. Which digits can safely share a box?"
  hint (hidden := true) "Put the digits $r$ and $10 - r$ in the same box: the boxes are $\\{0\\}, \\{1,9\\}, \\{2,8\\}, \\{3,7\\}, \\{4,6\\}, \\{5\\}$, only six of them."
  hint (hidden := true) "The box number of `x` is `min (x % 10) (10 - x % 10)`, an integer from 0 to 5; `.toNat` makes it a natural number. `Fintype.exists_ne_map_eq_of_card_lt` finds two indices in one box, and `omega` can do the remainders."
  hint (hidden := true) "Try `have hcard : Fintype.card (Fin 6) < Fintype.card (Fin 7) := by simp`."
  have hcard : Fintype.card (Fin 6) < Fintype.card (Fin 7) := by simp
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨(min (a i % 10) (10 - a i % 10)).toNat, by omega⟩ : Fin 6)) hcard
  have h' : (min (a i % 10) (10 - a i % 10)).toNat = (min (a j % 10) (10 - a j % 10)).toNat :=
    congrArg Fin.val h
  exact ⟨i, j, hij, by omega⟩

/-!
# Conclusion
The starting point: seven objects, six boxes. The only choice was which last digits to put together, and the conclusion ("difference or sum") told you.

# On paper
Let $r_i \in \{0, \ldots, 9\}$ be the remainder of $a_i$ on division by $10$, and sort the seven indices into the six boxes
$$\{0\},\ \{1, 9\},\ \{2, 8\},\ \{3, 7\},\ \{4, 6\},\ \{5\}$$
according to the box containing $r_i$. Every possible remainder lies in exactly one box. Since $7 > 6$, two different indices $i \ne j$ fall in the same box. Two remainders in the same box are either equal or add up to $10$.

If $r_i = r_j$, then $a_i - a_j \equiv r_i - r_j = 0 \pmod{10}$, so $10 \mid a_i - a_j$. If $r_i + r_j = 10$, then $a_i + a_j \equiv r_i + r_j = 10 \equiv 0 \pmod{10}$, so $10 \mid a_i + a_j$. In both cases $i$ and $j$ are as required.
-/
