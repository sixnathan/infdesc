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
id: gym-book-3.prime-factor-count
title: "Equal products of primes have equal length"
difficulty: 3
tags: number-theory primes
---

# Intro
Stated for positive primes, as lists of natural numbers. (Negative primes change only signs: replacing each prime by its absolute value keeps both lengths.)
-/

/-- Always, sometimes or never: if $p_1 p_2 \cdots p_s = q_1 q_2 \cdots q_t$ with all $p_i, q_j$ prime, then $s = t$. Always. (Book, Exercise 7.E.29) -/
theorem book3_prime_factor_count (l₁ l₂ : List ℕ) (h₁ : ∀ p ∈ l₁, p.Prime) (h₂ : ∀ q ∈ l₂, q.Prime)
    (h : l₁.prod = l₂.prod) : l₁.length = l₂.length := by
  hint (hidden := true) "Induct on the first list. Its head $p$ divides the other product, so (Euclid) $p$ occurs in the other list; remove one copy from each side and cancel $p$."
  hint (hidden := true) "`List.perm_cons_erase`, `List.Perm.prod_eq`, `List.length_erase_of_mem` and `Nat.eq_of_mul_eq_mul_left`. Prove membership by a small induction on the list using `Nat.Prime.dvd_mul`."
  hint (hidden := true) "Try `induction l₁ generalizing l₂ with`."
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons q t =>
      exfalso
      have hq := h₂ q List.mem_cons_self
      have : q ∣ 1 := ⟨t.prod, by rw [List.prod_nil] at h; rw [h, List.prod_cons]⟩
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  | cons p t ih =>
    have hp := h₁ p List.mem_cons_self
    have hpd : p ∣ l₂.prod := ⟨t.prod, by rw [← h, List.prod_cons]⟩
    have mem : ∀ l : List ℕ, (∀ q ∈ l, q.Prime) → p ∣ l.prod → p ∈ l := by
      intro l
      induction l with
      | nil =>
        intro _ hd
        rw [List.prod_nil] at hd
        exact absurd (Nat.dvd_one.mp hd) hp.one_lt.ne'
      | cons q u ihl =>
        intro hl hd
        rw [List.prod_cons] at hd
        rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
        · rw [(Nat.prime_dvd_prime_iff_eq hp (hl q List.mem_cons_self)).mp hd]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem q (ihl (fun r hr => hl r (List.mem_cons_of_mem q hr)) hd)
    have hmem : p ∈ l₂ := mem l₂ h₂ hpd
    have hperm := List.perm_cons_erase hmem
    have e : t.prod = (l₂.erase p).prod := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← List.prod_cons, ← List.prod_cons, ← hperm.prod_eq, ← h, List.prod_cons]
    have ih' := ih (l₂.erase p) (fun q hq => h₁ q (List.mem_cons_of_mem p hq))
      (fun q hq => h₂ q (List.mem_of_mem_erase hq)) e
    rw [List.length_cons, ih', List.length_erase_of_mem hmem]
    have : 0 < l₂.length := List.length_pos_of_mem hmem
    omega

/-!
# On paper
Induct on $s$. If $s = 0$ the left side is $1$; a nonempty product of primes is at least $2$, so $t = 0$.
If $s \geq 1$, $p_1$ divides $q_1 \cdots q_t$, so by Euclid's lemma $p_1 \mid q_j$ for some $j$, whence $p_1 = q_j$.
Cancelling $p_1$ gives $p_2 \cdots p_s = \prod_{i \neq j} q_i$, a product of $t - 1$ primes, so by induction
$s - 1 = t - 1$ and $s = t$.
-/
