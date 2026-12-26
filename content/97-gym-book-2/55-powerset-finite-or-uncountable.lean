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
id: gym-book-2.powerset-finite-or-uncountable
title: Power sets of infinite sets
difficulty: 2
tags: countability
needs: countable
goal_form: intro he
---
-/

/-- If a set $X$ contains a copy of $\mathbb{N}$, that is, there is an injection $e : \mathbb{N} \to X$, then $\mathcal{P}(X)$ is uncountable. So every power set is finite or uncountable. (Book, Exercise 6.2.25) -/
theorem gym_book2_powerset_finite_or_uncountable (X : Type) (e : ℕ → X) :
    Function.Injective e → ¬ Countable (Set X) := by
  hint (hidden := true) "Try `intro he`."
  intro he
  hint (hidden := true) "$U \\mapsto e[U]$ injects $\\mathcal{P}(\\mathbb{N})$ into $\\mathcal{P}(X)$, so $\\mathcal{P}(\\mathbb{N})$ would be countable."
  hint (hidden := true) "Try `intro hc` and `have hinj : Function.Injective (fun U : Set ℕ => e '' U)`. For it, `intro U V hUV`, `ext n`, and pass `e n` through `hUV`."
  hint (hidden := true) "Then `have hN : Countable (Set ℕ) := hinj.countable`, and finish as for $\\mathcal{P}(\\mathbb{N})$ with `exists_surjective_nat` and `Function.cantor_surjective`."
  intro hc
  have hinj : Function.Injective (fun U : Set ℕ => e '' U) := by
    intro U V hUV
    dsimp at hUV
    ext n
    constructor
    · intro hn
      have h1 : e n ∈ e '' U := Set.mem_image_of_mem e hn
      rw [hUV] at h1
      obtain ⟨m, hm, hmn⟩ := h1
      rw [← he hmn]
      exact hm
    · intro hn
      have h1 : e n ∈ e '' V := Set.mem_image_of_mem e hn
      rw [← hUV] at h1
      obtain ⟨m, hm, hmn⟩ := h1
      rw [← he hmn]
      exact hm
  have hN : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-!
# On paper
If $X$ is finite with $n$ elements, then $\mathcal{P}(X)$ is finite (it has $2^n$ elements); otherwise there is an injection $e : \mathbb{N} \to X$. Then $U \mapsto e[U]$ is an injection $\mathcal{P}(\mathbb{N}) \to \mathcal{P}(X)$: if $e[U] = e[V]$ and $n \in U$, then $e(n) \in e[V]$, so $e(n) = e(m)$ for some $m \in V$, and $n = m \in V$; symmetrically. If $\mathcal{P}(X)$ were countable, so would $\mathcal{P}(\mathbb{N})$ be, and there would be a surjection $\mathbb{N} \to \mathcal{P}(\mathbb{N})$, contradicting Cantor's theorem. So $\mathcal{P}(X)$ is uncountable.
-/
