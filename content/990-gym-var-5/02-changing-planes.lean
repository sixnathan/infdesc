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
id: gym-var-5.changing-planes
title: "Changing planes"
difficulty: 3
tags: induction relations
family: There is, inside there is
needs: relations peano
---
# Intro
`trip R n a b`: there are exactly `n` flights, one after the other, from `a` to `b`.
-/

/-- `n` flights lead from `a` to `b`. -/
def trip {X : Type} (R : X → X → Prop) : ℕ → X → X → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, R a c ∧ trip R n c b

/-- $R(a, b)$ means that there is a direct flight from $a$ to $b$. Then you can get from $a$ to $b$ with exactly $m + n$ flights if and only if there is a city $c$ that you can reach from $a$ with exactly $m$ flights, and from which you can reach $b$ with exactly $n$. -/
theorem var5_changing_planes {X : Type} (R : X → X → Prop) (m n : ℕ) (a b : X) :
    trip R (m + n) a b ↔ ∃ c, trip R m a c ∧ trip R n c b := by
  hint (hidden := true) "Induct on one of the two numbers. The definition of `trip` takes off the *first* flight. Which number does that suggest?"
  hint (hidden := true) "Induct on $m$, with the claim for every starting city $a$. After the first flight you are in another city."
  hint (hidden := true) "Try `induction m generalizing a with`. In the step, `rw [show m + 1 + n = m + n + 1 by omega]`."
  induction m generalizing a with
  | zero =>
    rw [show 0 + n = n by omega]
    constructor
    · intro h
      exact ⟨a, rfl, h⟩
    · rintro ⟨c, hc, h⟩
      have e : a = c := hc
      rw [e]
      exact h
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega]
    constructor
    · rintro ⟨d, h1, h2⟩
      obtain ⟨c, h3, h4⟩ := (ih d).mp h2
      exact ⟨c, ⟨d, h1, h3⟩, h4⟩
    · rintro ⟨c, ⟨d, h1, h3⟩, h4⟩
      exact ⟨d, h1, (ih d).mpr ⟨c, h3, h4⟩⟩

/-!
# Conclusion
This is $f^{m+n} = f^n \circ f^m$ for relations. The city in the middle is the point in the middle of a composite.

# On paper
Induction on $m$, for all $a$. For $m = 0$, $c = a$ is the only possible city, and both sides say that $n$ flights lead from $a$ to $b$. For $m + 1$: a trip with $m + 1 + n$ flights is a flight to some $d$ and a trip with $m + n$ flights from $d$ to $b$. By the hypothesis for $d$, the latter means: $m$ flights from $d$ to some $c$ and $n$ from $c$ to $b$. The flight to $d$ and the $m$ flights to $c$ are together a trip with $m + 1$ flights from $a$ to $c$.
-/
