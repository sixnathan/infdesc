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
id: gym-var-1.pairs-by-adding
title: "Adding one entry to the other"
difficulty: 3
tags: gcd strong-induction
family: The smallest closed set
needs: strong-induction division
---
-/

/-- A relation $S$ on $\mathbb{N}$ is *good* if $S(1,1)$ holds and $S(a,b)$ always implies $S(a+b, b)$ and $S(a, a+b)$. For $a, b \in \mathbb{N}$: $S(a,b)$ holds for every good $S$ if and only if $a$ and $b$ are positive and coprime. -/
theorem gym_var1_pairs_by_adding (a b : ℕ) :
    (∀ S : ℕ → ℕ → Prop, S 1 1 → (∀ x y, S x y → S (x + y) y) → (∀ x y, S x y → S x (x + y)) →
      S a b) ↔ 0 < a ∧ 0 < b ∧ Nat.Coprime a b := by
  hint (hidden := true) "Which good relation should you choose for ($\\Rightarrow$)? For ($\\Leftarrow$): if $(a,b)$ was made by a rule, which rule was the last one? Useful: `Nat.coprime_add_self_left : Nat.Coprime (m + n) n ↔ Nat.Coprime m n`, `Nat.coprime_self_add_right : Nat.Coprime m (m + n) ↔ Nat.Coprime m n` and `Nat.coprime_self n : Nat.Coprime n n ↔ n = 1`."
  hint (hidden := true) "Work backwards from $(a,b)$: subtract the smaller number from the larger. When does this stop?"
  hint (hidden := true) "Strong induction on $a + b$. If $a < b$, then $(a, b-a)$ is coprime and has a smaller sum. If $a = b$ and they are coprime, both are $1$."
  hint (hidden := true) "Try `constructor`. For ($\\Leftarrow$) prove `∀ n x y, x + y = n → 0 < x → 0 < y → Nat.Coprime x y → S x y` with `Nat.strong_induction_on`."
  constructor
  · intro h
    apply h (fun x y => 0 < x ∧ 0 < y ∧ Nat.Coprime x y)
    · norm_num
    · rintro x y ⟨hx, hy, hxy⟩
      refine ⟨by omega, hy, ?_⟩
      exact Nat.coprime_add_self_left.mpr hxy
    · rintro x y ⟨hx, hy, hxy⟩
      refine ⟨hx, by omega, ?_⟩
      exact Nat.coprime_self_add_right.mpr hxy
  · rintro ⟨ha, hb, hab⟩ S h1 hl hr
    have key : ∀ n x y, x + y = n → 0 < x → 0 < y → Nat.Coprime x y → S x y := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x y hn hx hy hxy
        rcases lt_trichotomy x y with hlt | heq | hgt
        · obtain ⟨z, rfl⟩ : ∃ z, y = x + z := ⟨y - x, by omega⟩
          apply hr
          apply ih (x + z) (by omega) x z rfl hx (by omega)
          exact Nat.coprime_self_add_right.mp hxy
        · rw [← heq] at hxy ⊢
          have hx1 : x = 1 := (Nat.coprime_self x).mp hxy
          rw [hx1]
          exact h1
        · obtain ⟨z, rfl⟩ : ∃ z, x = z + y := ⟨x - y, by omega⟩
          apply hl
          apply ih (z + y) (by omega) z y rfl (by omega) hy
          exact Nat.coprime_add_self_left.mp hxy
    exact key (a + b) a b rfl ha hb hab

/-!
# Conclusion
The upper bound is the same trick as before: coprime pairs form a good relation. The lower bound needed a new idea. Building forwards does not show how to reach a given pair, but undoing the rules does: that is Euclid's algorithm.

# On paper
($\Rightarrow$) Let $S(x,y)$ mean that $x, y$ are positive and coprime. It is good: $S(1,1)$ holds, and a common divisor of $x+y$ and $y$ divides $x$ and $y$, so if $x, y$ are coprime, then so are $x+y, y$; likewise $x, x+y$. So if $(a,b)$ is in every good relation, $a, b$ are positive and coprime.

($\Leftarrow$) Let $S$ be good. We show $S(x,y)$ for all positive coprime $x, y$ by strong induction on $x + y$.

- If $x = y$, then $x$ divides both, so $x = y = 1$, and $S(1,1)$ holds.
- If $x < y$, put $z = y - x > 0$. Then $x, z$ are coprime, because a common divisor of $x$ and $z$ divides $y$. Also $x + z = y < x + y$. By hypothesis $S(x,z)$, so $S(x, x+z)$, that is, $S(x,y)$.
- If $x > y$, put $z = x - y$. In the same way $S(z,y)$ holds, so $S(z+y, y)$, that is, $S(x,y)$.
-/
