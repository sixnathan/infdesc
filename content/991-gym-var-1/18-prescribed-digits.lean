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
id: gym-var-1.prescribed-digits
title: "Prescribed digits"
difficulty: 3
tags: induction divisibility general
family: Strengthening the induction hypothesis
needs: finite-sets division
goal_form: intro hpm D hD n
---
# Intro
Digits are written last digit first, now in base $b$. The lemma `valueIn_append`, proved above the statement, describes putting a digit in front.
-/

/-- The number with the given digits in base `b`, last digit first. -/
def valueIn (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: l => d + b * valueIn b l

/-- Writing a further digit in front of a number. -/
theorem valueIn_append (b : ℕ) (l : List ℕ) (d : ℕ) :
    valueIn b (l ++ [d]) = valueIn b l + b ^ l.length * d := by
  induction l with
  | nil => simp [valueIn]
  | cons a l ih =>
    simp only [List.cons_append, valueIn, ih, List.length_cons, pow_succ]
    ring

/-- Let $p, m \in \mathbb{N}$ be coprime, and let $D \subseteq \mathbb{N}$ be a set of digits such that every integer is congruent modulo $p$ to some $d \in D$. Then for every $n \in \mathbb{N}$, some nonempty string of digits from $D$ is, read in base $pm$, a multiple of $p^n$. -/
theorem gym_var1_prescribed_digits (p m : ℕ) :
    Nat.Coprime m p → ∀ (D : Set ℕ), (∀ r : ℤ, ∃ d ∈ D, (p : ℤ) ∣ d - r) → ∀ n : ℕ, ∃ l : List ℕ, l ≠ [] ∧ (∀ d ∈ l, d ∈ D) ∧ p ^ n ∣ valueIn (p * m) l := by
  hint (hidden := true) "Try `intro hpm D hD n`."
  intro hpm D hD n
  hint (hidden := true) "Base ten, $p = 2$, $m = 5$ and $D = \\{1, 2\\}$ is a problem you may have solved. Which facts about $2$, $5$ and $\\{1,2\\}$ did you use? Useful: `Nat.Coprime.pow_left k : Nat.Coprime m p → Nat.Coprime (m ^ k) p`."
  hint (hidden := true) "Strings of length exactly $n$. If the old value is $p^n c$, a new digit $d$ in front gives $p^n(c + m^n d)$. So you need $d \\in D$ with $p \\mid c + m^n d$."
  hint (hidden := true) "$m^n$ and $p$ are coprime, so $m^n a + p b = 1$ for some integers $a, b$. Choose $d \\equiv -ac \\pmod p$."
  hint (hidden := true) "Try `have digit : ∀ k c : ℕ, ∃ d ∈ D, p ∣ c + m ^ k * d := by ...`. Bézout's identity is `Nat.gcd_eq_gcd_ab (m ^ k) p`, and `Nat.Coprime.pow_left k hpm` says that this gcd is $1$."
  have digit : ∀ k c : ℕ, ∃ d ∈ D, p ∣ c + m ^ k * d := by
    intro k c
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * ((m ^ k : ℕ) : ℤ) + b * p = 1 := by
      have hg := Nat.gcd_eq_gcd_ab (m ^ k) p
      rw [Nat.Coprime.pow_left k hpm] at hg
      use Nat.gcdA (m ^ k) p, Nat.gcdB (m ^ k) p
      push_cast at hg ⊢
      linarith
    obtain ⟨d, hdD, q, hq⟩ := hD (-(a * c))
    use d
    constructor
    · exact hdD
    · have hdvd' : (p : ℤ) ∣ ((c + m ^ k * d : ℕ) : ℤ) := by
        use b * c + m ^ k * q
        have hd : (d : ℤ) = p * q - a * c := by linarith
        push_cast at hab ⊢
        rw [hd]
        calc (c : ℤ) + m ^ k * (p * q - a * c)
            = (a * m ^ k + b * p) * c + m ^ k * (p * q - a * c) := by rw [hab, one_mul]
          _ = p * (b * c + m ^ k * q) := by ring
      exact_mod_cast hdvd'
  have key : ∀ k, ∃ l : List ℕ, l.length = k ∧ (∀ d ∈ l, d ∈ D) ∧ p ^ k ∣ valueIn (p * m) l := by
    intro k
    induction k with
    | zero =>
      use []
      simp
    | succ k ih =>
      obtain ⟨l, hlen, hdig, c, hc⟩ := ih
      obtain ⟨d, hdD, e, he⟩ := digit k c
      use l ++ [d]
      refine ⟨?_, ?_, ?_⟩
      · simp [hlen]
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hdig x h
        · rw [List.mem_singleton.mp h]
          exact hdD
      · use e
        rw [valueIn_append, hlen, hc, mul_pow]
        calc p ^ k * c + p ^ k * m ^ k * d = p ^ k * (c + m ^ k * d) := by ring
          _ = p ^ (k + 1) * e := by
            rw [he]
            ring
  obtain ⟨l, hlen, hdig, hdvd⟩ := key (n + 1)
  use l
  refine ⟨?_, hdig, ?_⟩
  · intro h
    rw [h] at hlen
    simp at hlen
  · rw [pow_succ] at hdvd
    exact dvd_trans (dvd_mul_right (p ^ n) p) hdvd

/-!
# Conclusion
*Only ones and twos* with every number replaced by a letter. The strengthening ("exactly $n$ digits") is unchanged; "odd plus odd is even" became Bézout's identity. With $p = 5$, $m = 2$: every power of $5$ has a multiple with digits $1$ to $5$ only.

# On paper
*Choosing a digit.* For all $k, c \in \mathbb{N}$ there is $d \in D$ with $p \mid c + m^k d$: since $m^k$ and $p$ are coprime, $a m^k + bp = 1$ for some $a, b \in \mathbb{Z}$. Choose $d \in D$ with $d \equiv -ac \pmod p$. Then $c + m^k d \equiv c - a m^k c = c(1 - a m^k) = cbp \equiv 0 \pmod p$.

*Claim:* for every $k$ some string of exactly $k$ digits from $D$ has value divisible by $p^k$. For $k = 0$ take the empty string, with value $0$. Given a string of $k$ digits with value $p^k c$, choose $d \in D$ with $p \mid c + m^k d$ and write it in front. The new value is
$$p^k c + (pm)^k d = p^k(c + m^k d),$$
a multiple of $p^{k+1}$, and the string has $k+1$ digits.

For the theorem, take the string from the claim for $k = n+1$. It is nonempty, and its value is divisible by $p^{n+1}$, hence by $p^n$.
-/
