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
tags: primes number-theory
needs: primes
goal_form: intro h₁ h₂ h
---
-/

/-- If $p_1 p_2 \cdots p_s = q_1 q_2 \cdots q_t$ with all $p_i, q_j$ prime, then $s = t$. Here the primes are positive, given as lists of natural numbers. (Book, Exercise 7.E.29) -/
theorem book3_prime_factor_count (l₁ l₂ : List ℕ) :
    (∀ p ∈ l₁, p.Prime) → (∀ q ∈ l₂, q.Prime) → l₁.prod = l₂.prod → l₁.length = l₂.length := by
  hint (hidden := true) "Try `intro h₁ h₂ h`."
  intro h₁ h₂ h
  hint (hidden := true) "Facts not met in the story: `Nat.eq_of_mul_eq_mul_left : 0 < a → a * b = a * c → b = c` and `List.length_cons : (a :: l).length = l.length + 1`."
  hint (hidden := true) "First show: if a prime $p$ divides the product of a list of primes, then that product is $p$ times the product of a list of primes one shorter. Then induct on `l₁`, for every `l₂`, and cancel $p$."
  hint (hidden := true) "```
have split : ∀ p : ℕ, p.Prime → ∀ l : List ℕ, (∀ q ∈ l, q.Prime) → p ∣ l.prod →
    ∃ u : List ℕ, (∀ q ∈ u, q.Prime) ∧ l.prod = p * u.prod ∧ l.length = u.length + 1 := by
```"
  have split : ∀ p : ℕ, p.Prime → ∀ l : List ℕ, (∀ q ∈ l, q.Prime) → p ∣ l.prod →
      ∃ u : List ℕ, (∀ q ∈ u, q.Prime) ∧ l.prod = p * u.prod ∧ l.length = u.length + 1 := by
    intro p hp l
    hint (hidden := true) "Try `induction l with`, as in the story's level on primes in a list."
    induction l with
    | nil =>
      hint (hidden := true) "A prime does not divide `1`. Try `intro _ hd`, `rw [List.prod_nil] at hd`."
      intro _ hd
      rw [List.prod_nil] at hd
      have h1 := Nat.dvd_one.mp hd
      have h2 := hp.two_le
      omega
    | cons q u ih =>
      intro hl hd
      have hu : ∀ r ∈ u, r.Prime := fun r hr => hl r (List.mem_cons_of_mem q hr)
      rw [List.prod_cons] at hd
      hint (hidden := true) "Euclid's lemma: `(Nat.Prime.dvd_mul hp).mp hd`."
      rcases (Nat.Prime.dvd_mul hp).mp hd with hq | hq
      · hint (hidden := true) "Then `p = q`, and `u` is the list. Try `have hpq := (Nat.prime_dvd_prime_iff_eq hp (hl q List.mem_cons_self)).mp hq`."
        have hpq := (Nat.prime_dvd_prime_iff_eq hp (hl q List.mem_cons_self)).mp hq
        refine ⟨u, hu, ?_, ?_⟩
        · rw [List.prod_cons, hpq]
        · rw [List.length_cons]
      · hint (hidden := true) "Try `obtain ⟨v, hv, hprod, hlen⟩ := ih hu hq`; the list is `q :: v`."
        obtain ⟨v, hv, hprod, hlen⟩ := ih hu hq
        refine ⟨q :: v, ?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with hr | hr
          · rw [hr]
            exact hl q List.mem_cons_self
          · exact hv r hr
        · rw [List.prod_cons, List.prod_cons, hprod]
          ring
        · rw [List.length_cons, List.length_cons, hlen]
  hint (hidden := true) "Try `induction l₁ generalizing l₂ with`."
  induction l₁ generalizing l₂ with
  | nil =>
    hint (hidden := true) "If `l₂` is not empty, its first prime divides `1`. Try `cases l₂ with`."
    cases l₂ with
    | nil => rfl
    | cons q t =>
      exfalso
      have hq := h₂ q List.mem_cons_self
      have hd : q ∣ 1 := ⟨t.prod, by rw [List.prod_nil] at h; rw [h, List.prod_cons]⟩
      have h1 := Nat.dvd_one.mp hd
      have h2 := hq.two_le
      omega
  | cons p t ih =>
    have hp := h₁ p List.mem_cons_self
    have hpd : p ∣ l₂.prod := ⟨t.prod, by rw [← h, List.prod_cons]⟩
    hint (hidden := true) "Try `obtain ⟨u, hu, hprod, hlen⟩ := split p hp l₂ h₂ hpd`."
    obtain ⟨u, hu, hprod, hlen⟩ := split p hp l₂ h₂ hpd
    hint (hidden := true) "Cancel `p`: try `have e : t.prod = u.prod := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← List.prod_cons, h, hprod])`."
    have e : t.prod = u.prod := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← List.prod_cons, h, hprod])
    hint (hidden := true) "Try `rw [List.length_cons, hlen, ih u (fun q hq => h₁ q (List.mem_cons_of_mem p hq)) hu e]`."
    rw [List.length_cons, hlen, ih u (fun q hq => h₁ q (List.mem_cons_of_mem p hq)) hu e]

/-!
# On paper
First, if a prime $p$ divides a product $r_1 \cdots r_n$ of primes, then by Euclid's lemma $p \mid r_j$ for some $j$,
so $p = r_j$, and the product is $p$ times the product of the other $n - 1$ primes.

Now induct on $s$. If $s = 0$ the left side is $1$; a nonempty product of primes is at least $2$, so $t = 0$.
If $s \geq 1$, $p_1$ divides $q_1 \cdots q_t$, so $q_1 \cdots q_t = p_1 \cdot Q$ with $Q$ a product of $t - 1$ primes.
Cancelling $p_1$ gives $p_2 \cdots p_s = Q$, so by induction $s - 1 = t - 1$ and $s = t$.
-/
