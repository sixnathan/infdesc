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
id: gym-var-4.every-algorithm
title: "Every algorithm"
family: What a single move does
difficulty: 3
tags: processes termination strong-induction
needs: strong-induction
goal_form: intro hR s hs
---

# Intro

`Reaches R s t`: some finite number of steps of `R` leads from `s` to `t`. Think of `R` as a program that may have several possible next steps.
-/

/-- `Reaches R s t`: zero or more steps of `R` lead from `s` to `t`. -/
inductive Reaches {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (s : α) : Reaches R s s
  | step {s x t : α} : R s x → Reaches R x t → Reaches R s t

/-- Let $R$ be a relation on a set of states ($R(x, y)$: the system can step from $x$ to $y$), $I$ a property of states, and $\mu$ a function from states to $\mathbb{N}$. Suppose that every step from a state with $I$ leads to a state with $I$ and a smaller value of $\mu$. Then from every state $s$ with $I$: (1) some state $t$ with $I$ can be reached in which no step is possible; (2) no infinite sequence of steps starts at $s$. -/
theorem gym_var_4_every_algorithm {α : Type} (R : α → α → Prop) (I : α → Prop) (μ : α → ℕ) :
    (∀ x y, I x → R x y → I y ∧ μ y < μ x) → ∀ s : α, I s → ((∃ t, Reaches R s t ∧ I t ∧ ∀ y, ¬ R t y) ∧
      ¬ ∃ w : ℕ → α, w 0 = s ∧ ∀ n, R (w n) (w (n + 1))) := by
  hint (hidden := true) "Try `intro hR s hs`."
  intro hR s hs
  hint (hidden := true) "For (1), run the system from $s$ until it stops. What makes this a proof rather than a hope?"
  hint (hidden := true) "For (1) use strong induction on the value of $μ(s)$, for all $s$ at once. If no step is possible from $s$, take $t = s$; otherwise make one step. For (2), $I(w_n)$ and $μ(w_n) + n ≤ μ(s)$ for all $n$."
  hint (hidden := true) "State (1) as `∀ m s, μ s = m → I s → ∃ t, …`, and do `induction m using Nat.strong_induction_on`."
  hint (hidden := true) "Try `constructor`, then `have key : ∀ m, ∀ s, μ s = m → I s → ∃ t, Reaches R s t ∧ I t ∧ ∀ y, ¬ R t y := by`."
  constructor
  · have key : ∀ m, ∀ s, μ s = m → I s → ∃ t, Reaches R s t ∧ I t ∧ ∀ y, ¬ R t y := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro s hm hs
        by_cases h : ∃ x, R s x
        · obtain ⟨x, hx⟩ := h
          obtain ⟨hIx, hlt⟩ := hR s x hs hx
          obtain ⟨t, h1, h2, h3⟩ := ih (μ x) (by omega) x rfl hIx
          exact ⟨t, Reaches.step hx h1, h2, h3⟩
        · exact ⟨s, Reaches.refl s, hs, fun y hy => h ⟨y, hy⟩⟩
    exact key (μ s) s rfl hs
  · rintro ⟨w, h0, hw⟩
    have inv : ∀ n, I (w n) ∧ μ (w n) + n ≤ μ s := by
      intro n
      induction n with
      | zero =>
        rw [h0]
        exact ⟨hs, by omega⟩
      | succ n ih =>
        have h1 := hR _ _ ih.1 (hw n)
        exact ⟨h1.1, by omega⟩
    have := (inv (μ s + 1)).2
    omega

/-!
# Conclusion
The general theorem behind the family: an invariant $I$ tells you *what* holds at the end, a decreasing measure $\mu$ *that* there is an end. Together they prove that a program is correct. The measure may rely on the invariant.

# On paper
(1) By strong induction on $m$ we show: every state $s$ with $I(s)$ and $\mu(s) = m$ can reach a state $t$ with $I(t)$ from which no step is possible. Let $s$ be such a state, and assume the claim for all smaller values.

- If no step is possible from $s$, take $t = s$, reached by zero steps.
- Otherwise there is a step from $s$ to some $x$. By assumption $I(x)$ and $\mu(x) < \mu(s) = m$. The induction hypothesis for $x$ gives a $t$, reachable from $x$, with $I(t)$ and no possible step. Putting the step from $s$ to $x$ in front, $t$ is reachable from $s$.

(2) Suppose $s = w_0, w_1, w_2, \dots$ is an infinite sequence of steps. By induction on $n$, $I(w_n)$ holds and $\mu(w_n) + n \le \mu(s)$: this is clear for $n = 0$, and each step preserves $I$ and lowers $\mu$ by at least $1$. For $n = \mu(s) + 1$ we get $\mu(s) + 1 \le \mu(s)$, a contradiction.
-/
