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
id: gym-251.chameleons
title: Chameleons
difficulty: 2
tags: invariants modular
needs: inductive-sets
---
-/

/-- `Meet r g b`: the counts `r` red, `g` green, `b` blue can occur. -/
inductive Meet : ℕ → ℕ → ℕ → Prop
  | start : Meet 13 15 17
  | rg {r g b : ℕ} : Meet (r + 1) (g + 1) b → Meet r g (b + 2)
  | rb {r g b : ℕ} : Meet (r + 1) g (b + 1) → Meet r (g + 2) b
  | gb {r g b : ℕ} : Meet r (g + 1) (b + 1) → Meet (r + 2) g b

/-- An island has $13$ red, $15$ green and $17$ blue chameleons. When two of different colours meet, both turn into the third colour. The chameleons can never all have the same colour. -/
theorem gym_251_chameleons : ¬ (Meet 45 0 0 ∨ Meet 0 45 0 ∨ Meet 0 0 45) := by
  hint (hidden := true) "Find an invariant of the counts $(r, g, b)$ modulo $3$. How does $r - g$ change at each meeting?"
  hint (hidden := true) "Show `∀ r g b, Meet r g b → (r + 2 * g) % 3 = 1` by induction on the derivation."
  hint (hidden := true) "Try `have inv : ∀ r g b, Meet r g b → (r + 2 * g) % 3 = 1 := by`."
  have inv : ∀ r g b, Meet r g b → (r + 2 * g) % 3 = 1 := by
    intro r g b h
    induction h with
    | start => rfl
    | rg _ ih => omega
    | rb _ ih => omega
    | gb _ ih => omega
  rintro (h | h | h)
  · have := inv _ _ _ h
    omega
  · have := inv _ _ _ h
    omega
  · have := inv _ _ _ h
    omega

/-!
# On paper
Consider $r - g \bmod 3$. A red-green meeting lowers both $r$ and $g$ by $1$; a red-blue meeting changes $r - g$ by $-1 - 2 = -3$; a green-blue one by $2 + 1 = 3$. So $r - g \bmod 3$ never changes, and it starts as $13 - 15 \equiv 1$. If all $45$ chameleons had one colour, $(r, g)$ would be $(45, 0)$, $(0, 45)$ or $(0, 0)$, each with $r - g \equiv 0 \pmod 3$. Impossible.
-/
