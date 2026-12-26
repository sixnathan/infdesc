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
id: gym-var-1.ones-and-twos
title: "Only ones and twos"
difficulty: 3
tags: induction divisibility
family: Strengthening the induction hypothesis
needs: strong-induction division
---
# Intro
A number is given by the list of its decimal digits, *last digit first*. The lemma `value_append`, proved above the statement, says what happens when a digit is put in front of the number (at the end of the list).
-/

/-- The number whose decimal digits are the entries of a list, last digit first:
`value [2, 1, 1] = 112`. -/
def value : List ℕ → ℕ
  | [] => 0
  | d :: l => d + 10 * value l

/-- Writing a further digit in front of a number. -/
theorem value_append (l : List ℕ) (d : ℕ) : value (l ++ [d]) = value l + 10 ^ l.length * d := by
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    simp only [List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

/-- For every $n \in \mathbb{N}$ there is a positive multiple of $2^n$ whose decimal digits are all $1$ or $2$. (The digits are given as a nonempty list, last digit first.) -/
theorem gym_var1_ones_and_twos (n : ℕ) :
    ∃ l : List ℕ, l ≠ [] ∧ (∀ d ∈ l, d = 1 ∨ d = 2) ∧ 2 ^ n ∣ value l := by
  hint (hidden := true) "Find such multiples of $2$, $4$, $8$, $16$. Can each one be made from the one before by changing as little as possible? How many digits do they have?"
  hint (hidden := true) "Put a new digit $d$ in front: $N$ becomes $N + 10^k d$, where $k$ is the number of digits of $N$. For which $k$ are $N$ and $10^k d$ easy to compare modulo $2^{n+1}$?"
  hint (hidden := true) "Prove that there is such a multiple of $2^n$ with *exactly* $n$ digits. If $N = 2^n c$, the new number is $2^n(c + 5^n d)$: take $d = 1$ if $c$ is odd and $d = 2$ if $c$ is even."
  hint (hidden := true) "Try `have key : ∀ n, ∃ l : List ℕ, l.length = n ∧ (∀ d ∈ l, d = 1 ∨ d = 2) ∧ 2 ^ n ∣ value l := by ...`."
  have key : ∀ n, ∃ l : List ℕ, l.length = n ∧ (∀ d ∈ l, d = 1 ∨ d = 2) ∧ 2 ^ n ∣ value l := by
    intro n
    induction n with
    | zero =>
      use []
      simp
    | succ k ih =>
      obtain ⟨l, hlen, hdig, c, hc⟩ := ih
      have hd : ∃ d, (d = 1 ∨ d = 2) ∧ 2 ∣ c + 5 ^ k * d := by
        have h5 : 5 ^ k % 2 = 1 := by
          rw [Nat.pow_mod]
          simp
        rcases Nat.even_or_odd' c with ⟨e, he | he⟩
        · use 2
          constructor
          · right
            rfl
          · omega
        · use 1
          constructor
          · left
            rfl
          · omega
      obtain ⟨d, hd12, e, he⟩ := hd
      use l ++ [d]
      refine ⟨?_, ?_, ?_⟩
      · simp [hlen]
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hdig x h
        · rw [List.mem_singleton.mp h]
          exact hd12
      · use e
        rw [value_append, hlen, hc, show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
        calc 2 ^ k * c + 2 ^ k * 5 ^ k * d = 2 ^ k * (c + 5 ^ k * d) := by ring
          _ = 2 ^ (k + 1) * e := by
            rw [he]
            ring
  obtain ⟨l, hlen, hdig, hdvd⟩ := key (n + 1)
  use l
  refine ⟨?_, hdig, ?_⟩
  · intro h
    rw [h] at hlen
    simp at hlen
  · exact dvd_trans (pow_dvd_pow 2 (by omega)) hdvd

/-!
# Conclusion
Again the claim as stated gives too little: the induction hypothesis must also say *how many* digits there are. Strengthening an existence claim means promising extra properties of the object you build.

# On paper
*Claim:* for every $n$ there is a number $N$ with exactly $n$ digits, all $1$ or $2$, and $2^n \mid N$.

For $n = 0$ take the empty string of digits, with value $0$. Suppose $N = 2^n c$ has $n$ digits, all $1$ or $2$. Writing a digit $d$ in front gives
$$N' = N + 10^n d = 2^n(c + 5^n d),$$
which has $n+1$ digits. Since $5^n$ is odd: if $c$ is odd, then $c + 5^n \cdot 1$ is even, and we take $d = 1$. If $c$ is even, then $c + 5^n \cdot 2$ is even, and we take $d = 2$. In both cases $2^{n+1} \mid N'$. This proves the claim.

Given $n$, use the claim for $n+1$: it gives a number with $n+1 \geq 1$ digits (so a nonempty list), all $1$ or $2$, divisible by $2^{n+1}$ and hence by $2^n$. It is positive because its digits are.
-/
