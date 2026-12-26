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
id: gym-var-1.safe-systems
title: "When nothing bad ever happens"
difficulty: 3
tags: invariants induction general
family: Strengthening the induction hypothesis
needs: functions peano
---
-/

/-- A system has a set $S$ of states; some states are initial, and $s \to t$ means that the system can step from $s$ to $t$. Let $P$ be a property of states. Every state that can be reached from an initial state in finitely many steps has $P$ if and only if there is a property $Q$ such that: every initial state has $Q$; if $s$ has $Q$ and $s \to t$, then $t$ has $Q$; and $Q$ implies $P$. (A run of $n$ steps is given as a sequence $r$ of which only $r_0, \dots, r_n$ matter.) -/
theorem gym_var1_safe_systems {S : Type} (init : S → Prop) (step : S → S → Prop) (P : S → Prop) :
    (∀ (n : ℕ) (r : ℕ → S), init (r 0) → (∀ i < n, step (r i) (r (i + 1))) → P (r n)) ↔
      ∃ Q : S → Prop, (∀ s, init s → Q s) ∧ (∀ s t, Q s → step s t → Q t) ∧ ∀ s, Q s → P s := by
  hint (hidden := true) "One direction is an ordinary induction. In the other you must invent $Q$ knowing nothing about the system. Which is the strongest property that all reachable states share?"
  hint (hidden := true) "Let $Q(t)$ say: $t$ can be reached, that is, $t = r_n$ for some run $r$ of $n$ steps from an initial state."
  hint (hidden := true) "For the step condition, lengthen a run: keep $r_0, \\dots, r_n$ and put $t$ after them. In Lean: `fun i => if i ≤ n then r i else t`."
  hint (hidden := true) "Try `constructor`, `intro h`, then `use fun t => ∃ (n : ℕ) (r : ℕ → S), init (r 0) ∧ (∀ i < n, step (r i) (r (i + 1))) ∧ r n = t`."
  constructor
  · intro h
    use fun t => ∃ (n : ℕ) (r : ℕ → S), init (r 0) ∧ (∀ i < n, step (r i) (r (i + 1))) ∧ r n = t
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      use 0, fun _ => s
      refine ⟨hs, ?_, rfl⟩
      intro i hi
      omega
    · rintro s t ⟨n, r, h0, hr, hn⟩ hst
      use n + 1, fun i => if i ≤ n then r i else t
      refine ⟨?_, ?_, ?_⟩
      · simp [h0]
      · intro i hi
        by_cases hin : i < n
        · have h1 : i ≤ n := by omega
          have h2 : i + 1 ≤ n := by omega
          simp only [h1, h2, if_true]
          exact hr i hin
        · have h1 : i = n := by omega
          simp [h1, hn, hst]
      · simp
    · rintro s ⟨n, r, h0, hr, hn⟩
      rw [← hn]
      exact h n r h0 hr
  · rintro ⟨Q, hinit, hstep, hQP⟩ n r h0 hr
    apply hQP
    induction n with
    | zero => exact hinit _ h0
    | succ n ih =>
      apply hstep (r n)
      · apply ih
        intro i hi
        exact hr i (by omega)
      · exact hr n (by omega)

/-!
# Conclusion
The general fact behind the last three problems: if a claim about a process is true, then *some* strengthening of it can be proved by plain induction. The theorem promises that $Q$ exists; finding a $Q$ you can work with is still your job.

# On paper
($\Leftarrow$) Let $Q$ be as described and let $r_0 \to r_1 \to \dots \to r_n$ with $r_0$ initial. Then $r_0$ has $Q$, and if $r_i$ has $Q$, then so has $r_{i+1}$. By induction $r_n$ has $Q$, and hence $P$.

($\Rightarrow$) Suppose every reachable state has $P$. Let $Q(t)$ mean that $t$ is reachable: there are $n$ and a run $r_0 \to \dots \to r_n = t$ with $r_0$ initial.

- An initial state $s$ is reachable by the run of $0$ steps $r_0 = s$.
- If $s$ is reachable, by $r_0 \to \dots \to r_n = s$, and $s \to t$, then $r_0 \to \dots \to r_n \to t$ is a run of $n+1$ steps, so $t$ is reachable.
- $Q$ implies $P$: that is the assumption.
-/
