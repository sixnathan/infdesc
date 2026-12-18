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
id: gym-var-5.a-cipher
title: "A cipher"
difficulty: 1
tags: functions inverses modular injective
family: Undoing a step
disabled_tactics: decide
blocked_theorems: of_decide_eq_true decide_eq_true_iff true_eq_decide_iff Bool.of_decide_true Bool.decide_iff
---
-/

/-- Letters are the numbers $0, \dots, 25$, and $x$ is encrypted as $5x + 3$ modulo $26$. (1) $21(y + 23)$ modulo $26$ decrypts. (2) No two letters are encrypted as the same letter. (3) With $4x + 3$ instead, some are. -/
theorem var5_a_cipher :
    (∀ x < 26, 21 * ((5 * x + 3) % 26 + 23) % 26 = x) ∧
    (∀ x < 26, ∀ y < 26, (5 * x + 3) % 26 = (5 * y + 3) % 26 → x = y) ∧
    ¬ ∀ x < 26, ∀ y < 26, (4 * x + 3) % 26 = (4 * y + 3) % 26 → x = y := by
  hint (hidden := true) "Do you have to calculate for (2), or does it follow from (1)? For (3), look for $x \\ne y$ with $4x$ and $4y$ equal modulo $26$."
  hint (hidden := true) "(3): $4 \\cdot 13 = 52 = 2 \\cdot 26$."
  hint (hidden := true) "Try `refine ⟨?_, ?_, ?_⟩`. `omega` can calculate with remainders."
  have undo : ∀ x < 26, 21 * ((5 * x + 3) % 26 + 23) % 26 = x := by
    intro x hx
    omega
  refine ⟨undo, ?_, ?_⟩
  · intro x hx y hy h
    rw [← undo x hx, h, undo y hy]
  · intro h
    have k := h 0 (by omega) 13 (by omega) (by omega)
    omega

/-!
# Conclusion
If a step can be undone, it loses nothing. (2) needs no calculation once (1) is there.

# On paper
(1) $21(5x + 3 + 23) = 105x + 546 = x + 26(4x + 21) \equiv x \pmod{26}$. (2) If $x$ and $y$ are encrypted as the same letter, decrypting it gives both $x$ and $y$, so $x = y$. (3) $4 \cdot 0 + 3 = 3$ and $4 \cdot 13 + 3 = 55 = 2 \cdot 26 + 3$.
-/
