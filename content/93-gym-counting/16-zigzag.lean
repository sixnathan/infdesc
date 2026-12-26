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
id: gym-counting.zigzag
title: Listing the integers
difficulty: 3
tags: bijection countability
needs: injections
---

# Intro

`zigzag` lists the integers as $0, -1, 1, -2, 2, \ldots$: even $n$ goes to $n/2$ and odd $n$ to
$-\lfloor n/2 \rfloor - 1$.
-/

/-- `zigzag n` is `n / 2` for even `n` and `-(n / 2) - 1` for odd `n`. -/
def zigzag (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ) - 1

/-- `zigzag` is a bijection $\mathbb{N} \to \mathbb{Z}$. -/
theorem gym_zigzag : Function.Bijective zigzag := by
  hint (hidden := true) "Split every case on the parity of the inputs. Once a parity is known, `simp only [zigzag, h, ↓reduceIte]` evaluates the `if`, and `omega` finishes."
  hint (hidden := true) "For surjectivity, $z \\ge 0$ comes from $2z$ and $z < 0$ from $-2z - 1$; use `Int.toNat` to make these naturals."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro a b h
    by_cases ha : a % 2 = 0
    · by_cases hb : b % 2 = 0
      · simp only [zigzag, ha, hb, ↓reduceIte] at h
        omega
      · simp only [zigzag, ha, hb, ↓reduceIte] at h
        omega
    · by_cases hb : b % 2 = 0
      · simp only [zigzag, ha, hb, ↓reduceIte] at h
        omega
      · simp only [zigzag, ha, hb, ↓reduceIte] at h
        omega
  · intro z
    by_cases hz : 0 ≤ z
    · use 2 * z.toNat
      have h : 2 * z.toNat % 2 = 0 := by omega
      simp only [zigzag, h, ↓reduceIte]
      omega
    · use 2 * (-z).toNat - 1
      have h : ¬ (2 * (-z).toNat - 1) % 2 = 0 := by omega
      simp only [zigzag, h, ↓reduceIte]
      omega

/-!
# On paper
Even inputs give the values $\ge 0$ and odd inputs the values $< 0$, so two inputs of different
parity never collide. On evens, $2q \mapsto q$ is injective; on odds, $2q + 1 \mapsto -q - 1$ is
injective. So the map is injective. For surjectivity, $z \ge 0$ is the image of $2z$, and $z < 0$
is the image of $-2z - 1$, which is odd with $\lfloor(-2z-1)/2\rfloor = -z - 1$. Hence
$|\mathbb{N}| = |\mathbb{Z}|$.
-/
