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
id: gym-var-1.linear-and-exponential
title: "Linear against exponential"
difficulty: 3
tags: induction quantifiers
family: The order of the quantifiers
needs: induction
---
-/

/-- (1) For every $c \in \mathbb{N}$ there is an $N \in \mathbb{N}$ such that $c\,n < 2^n$ for all $n \geq N$. (2) There is no $N \in \mathbb{N}$ such that for every $c \in \mathbb{N}$, $c\,n < 2^n$ for all $n \geq N$. -/
theorem gym_var1_linear_exponential :
    (∀ c : ℕ, ∃ N, ∀ n ≥ N, c * n < 2 ^ n) ∧ ¬ ∃ N, ∀ c : ℕ, ∀ n ≥ N, c * n < 2 ^ n := by
  hint (hidden := true) "In which part may $N$ depend on $c$? In the other part, who chooses first?"
  hint (hidden := true) "(1) What happens to both sides when $n$ goes up by one, compared with $c$ going up by one? (2) Given $N$, choose $c$ enormous."
  hint (hidden := true) "(1) Induct on $c$: if $c\\,n < 2^n$ for all $n \\geq N$, then $(c+1)(n+1) < 2 \\cdot 2^n$ for large $n$. Which $n$ are large enough? (2) Take $n = N+1$ and $c = 2^{N+1}$."
  hint (hidden := true) "Try `constructor`, `intro c`, `induction c with`. In the step, $N + c + 2$ works as the new threshold."
  constructor
  · intro c
    induction c with
    | zero =>
      use 0
      intro n _
      rw [zero_mul]
      positivity
    | succ c ih =>
      obtain ⟨N, hN⟩ := ih
      use N + c + 2
      intro n hn
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
      have h1 : c * (j + 1) < 2 ^ (j + 1) := hN (j + 1) (by omega)
      have h2 : j < 2 ^ j := Nat.lt_two_pow_self
      have h3 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      calc (c + 1) * (j + 1 + 1) = c * (j + 1) + (j + 1) + (c + 1) := by ring
        _ < 2 ^ (j + 1) + 2 ^ (j + 1) := by omega
        _ = 2 ^ (j + 1 + 1) := by ring
  · rintro ⟨N, hN⟩
    have h := hN (2 ^ (N + 1)) (N + 1) (by omega)
    have hpos : 0 < 2 ^ (N + 1) := by positivity
    nlinarith

/-!
# Conclusion
$\forall c\,\exists N$ is true and $\exists N\,\forall c$ is false: in the first, $N$ may react to $c$, in the second $c$ may react to $N$. The rest of the family asks when the stronger order can be had after all.

# On paper
(1) Induction on $c$. For $c = 0$: $0 < 2^n$ for all $n \geq 0$. Suppose $cm < 2^m$ for all $m \geq N$, and let $n \geq N + c + 2$. Put $m = n - 1$, so $m \geq N$, $m \geq c + 1$ and $m \geq 1$. From $m - 1 < 2^{m-1}$ we get $m \leq 2^{m-1}$, so $2m \leq 2^m$. Hence
$$(c+1)(m+1) = cm + m + (c+1) < 2^m + m + m \leq 2^m + 2^m = 2^{n}.$$
So $N + c + 2$ is a threshold for $c+1$.

(2) Suppose $N$ were such a number. Take $n = N+1 \geq N$ and $c = 2^{N+1}$. Then $cn = 2^{N+1}(N+1) \geq 2^{N+1} = 2^n$, which contradicts $cn < 2^n$.
-/
