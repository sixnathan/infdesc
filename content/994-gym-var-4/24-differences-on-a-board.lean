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
id: gym-var-4.differences-on-a-board
title: "Differences on a board"
family: What a single move does
difficulty: 3
tags: processes divisibility gcd
needs: inductive-sets division
goal_form: intro ha hb S h hend n
---

# Intro

`Board a b S`: starting from the numbers `a` and `b`, the set of numbers on the board can become `S`. `insert x S` is the set `S ∪ {x}`.
-/

/-- `Board a b S`: the set of numbers on the board can become `S`. -/
inductive Board (a b : ℕ) : Set ℕ → Prop
  | start : Board a b {a, b}
  | write {S : Set ℕ} {x y : ℕ} : Board a b S → x ∈ S → y ∈ S → y < x → Board a b (insert (x - y) S)

/-- Two positive integers $a, b$ are on a board. A move: choose two different numbers on the board and write down their difference (the larger minus the smaller). Suppose that no move can add a new number any more. Then, however the game was played, the numbers on the board are exactly the positive multiples of $\gcd(a, b)$ up to $\max(a, b)$. (Inspired by MIT 6.042J.) -/
theorem gym_var_4_differences_on_a_board (a b : ℕ) :
    0 < a → 0 < b → ∀ (S : Set ℕ), Board a b S → (∀ x ∈ S, ∀ y ∈ S, y < x → x - y ∈ S) → ∀ n : ℕ, (n ∈ S ↔ 0 < n ∧ n ≤ max a b ∧ Nat.gcd a b ∣ n) := by
  hint (hidden := true) "Try `intro ha hb S h hend n`."
  intro ha hb S h hend n
  hint (hidden := true) "One direction is true at every moment of the game. The other needs that the game is over. Which numbers must be there at the end?"
  hint (hidden := true) "Invariant: $a, b ∈ S$, and every number in $S$ is positive, at most $\\max(a, b)$ and divisible by $g = \\gcd(a, b)$. At the end, look at the smallest number $d$ in $S$: subtract it again and again."
  hint (hidden := true) "Every $x ∈ S$ is a multiple of $d$ (strong induction: $x - d ∈ S$ if $x ≠ d$). So $d$ divides $a$ and $b$, hence $d = g$. Then go down from $\\max(a, b)$ in steps of $g$."
  hint (hidden := true) "Try `have inv : ∀ S, Board a b S → a ∈ S ∧ b ∈ S ∧ ∀ x ∈ S, 0 < x ∧ x ≤ max a b ∧ Nat.gcd a b ∣ x := by`."
  have inv : ∀ S, Board a b S → a ∈ S ∧ b ∈ S ∧
      ∀ x ∈ S, 0 < x ∧ x ≤ max a b ∧ Nat.gcd a b ∣ x := by
    intro S h
    induction h with
    | start =>
      refine ⟨Or.inl rfl, Or.inr rfl, ?_⟩
      rintro x (rfl | rfl)
      · exact ⟨ha, le_max_left _ _, Nat.gcd_dvd_left _ _⟩
      · exact ⟨hb, le_max_right _ _, Nat.gcd_dvd_right _ _⟩
    | write _ hx hy hlt ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨Or.inr h1, Or.inr h2, ?_⟩
      rintro z (rfl | hz)
      · have hx' := h3 _ hx
        have hy' := h3 _ hy
        exact ⟨by omega, by omega, Nat.dvd_sub hx'.2.2 hy'.2.2⟩
      · exact h3 z hz
  obtain ⟨haS, hbS, hall⟩ := inv S h
  constructor
  · intro hn
    exact hall n hn
  · obtain ⟨d, hd, hmin⟩ : ∃ d ∈ S, ∀ x ∈ S, d ≤ x := by
      by_contra hno
      push Not at hno
      have none : ∀ m, ∀ x ∈ S, x ≤ m → False := by
        intro m
        induction m with
        | zero =>
          intro x hx hxm
          have := (hall x hx).1
          omega
        | succ m ih =>
          intro x hx hxm
          obtain ⟨y, hy, hyx⟩ := hno x hx
          exact ih y hy (by omega)
      exact none a a haS le_rfl
    have hdvd : ∀ x, x ∈ S → d ∣ x := by
      intro x
      induction x using Nat.strong_induction_on with
      | _ x ih =>
        intro hx
        have hdx := hmin x hx
        have hd0 := (hall d hd).1
        by_cases hxd : x = d
        · rw [hxd]
        · have h1 := ih (x - d) (by omega) (hend x hx d hd (by omega))
          have h2 := Nat.dvd_add h1 (Nat.dvd_refl d)
          rw [Nat.sub_add_cancel hdx] at h2
          exact h2
    have hdg : d = Nat.gcd a b :=
      Nat.dvd_antisymm (Nat.dvd_gcd (hdvd a haS) (hdvd b hbS)) (hall d hd).2.2
    have hmax : max a b ∈ S := by
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab]
        exact hbS
      · rw [max_eq_left hab]
        exact haS
    have down : ∀ j, j * d < max a b → max a b - j * d ∈ S := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [Nat.zero_mul]
        exact hmax
      | succ j ih =>
        intro hj
        rw [Nat.succ_mul] at hj ⊢
        have h1 := hend _ (ih (by omega)) d hd (by omega)
        rw [Nat.sub_sub] at h1
        exact h1
    rintro ⟨hn0, hnm, hgn⟩
    obtain ⟨p, hp⟩ := hdvd _ hmax
    rw [← hdg] at hgn
    obtain ⟨q, hq⟩ := hgn
    have hpq : q ≤ p := by
      by_contra hlt
      have h1 : d * p < d * q := Nat.mul_lt_mul_of_pos_left (by omega) (hall d hd).1
      omega
    have e : (p - q) * d + d * q = d * p := by
      rw [Nat.mul_comm (p - q) d, ← Nat.mul_add, Nat.sub_add_cancel hpq]
    have h1 := down (p - q) (by omega)
    have h2 : max a b - (p - q) * d = n := by omega
    rw [h2] at h1
    exact h1

/-!
# Conclusion
Synthesis with number theory. The invariant gives one inclusion. The other comes from the final position, where the game has become the Euclidean algorithm: the smallest number left must be the gcd.

# On paper
Let $g = \gcd(a,b)$ and $M = \max(a,b)$.

*At every moment* $a, b \in S$, and every $x \in S$ satisfies $0 < x \le M$ and $g \mid x$. This holds at the start, and a difference $x - y$ with $y < x$ of two such numbers is again positive, at most $M$, and a multiple of $g$. This proves "$\Rightarrow$".

*At the end* let $d$ be the least element of $S$. Every $x \in S$ is a multiple of $d$, by strong induction on $x$: if $x = d$ this is clear; otherwise $x > d$, so $x - d \in S$ because no new number can be written, $d \mid x - d$ by induction, and $d \mid x$. In particular $d \mid a$ and $d \mid b$, so $d \mid g$. As $d \in S$, also $g \mid d$. Hence $d = g$.

Now $M \in S$, and as long as $M - jg > g$, from $M - jg \in S$ and $g \in S$ we get $M - (j+1)g \in S$. So by induction $M - jg \in S$ whenever $jg < M$. Let $0 < n \le M$ with $g \mid n$. As $g \mid M$, $M - n = jg$ for some $j \ge 0$, and $jg < M$. Therefore $n = M - jg \in S$.
-/
