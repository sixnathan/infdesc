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
id: gym-var-4.words-that-grow
title: "Words that grow"
family: What a single move does
difficulty: 3
tags: processes words termination
needs: inductive-sets
---

# Intro

Words in two letters, written `true` (T) and `false` (F). `Step u v` says that `v` arises from `u` by replacing, at one place, a neighbouring pair TF by FFT.
-/

/-- `Step u v`: one occurrence of T F in `u` is replaced by F F T. -/
inductive Step : List Bool → List Bool → Prop
  | here (v : List Bool) : Step (true :: false :: v) (false :: false :: true :: v)
  | there (c : Bool) {u v : List Bool} : Step u v → Step (c :: u) (c :: v)

/-- In a finite word over the letters T, F, you may replace any neighbouring pair TF by FFT. Every move makes the word longer, but still the process always ends: there is no infinite sequence of words in which each word arises from the one before by one move. -/
theorem gym_var_4_words_that_grow :
    ¬ ∃ w : ℕ → List Bool, ∀ n, Step (w n) (w (n + 1)) := by
  hint (hidden := true) "Try TTF. Which letters are dangerous, and to which side do they move? Look for a number that gets smaller with every move."
  hint (hidden := true) "Define the number by recursion over the word: $μ$ of the empty word is $0$, an F in front adds something, a T in front multiplies. Choose them so that FFT… has a smaller value than TF…."
  hint (hidden := true) "$μ(Fv) = μ(v) + 1$ and $μ(Tv) = 3μ(v)$: TF$v$ has $3(x + 1)$ and FFT$v$ has $3x + 2$, where $x = μ(v)$. Both rules are strictly increasing, so the same holds behind any beginning. In Lean, `List.foldr` defines such a $μ$."
  hint (hidden := true) "Try `obtain ⟨μ, hF, hT⟩ : ∃ μ : List Bool → ℕ, (∀ l, μ (false :: l) = μ l + 1) ∧ ∀ l, μ (true :: l) = 3 * μ l := ⟨List.foldr (fun c x => if c then 3 * x else x + 1) 0, fun _ => rfl, fun _ => rfl⟩`."
  obtain ⟨μ, hF, hT⟩ : ∃ μ : List Bool → ℕ,
      (∀ l, μ (false :: l) = μ l + 1) ∧ ∀ l, μ (true :: l) = 3 * μ l :=
    ⟨List.foldr (fun c x => if c then 3 * x else x + 1) 0, fun _ => rfl, fun _ => rfl⟩
  have dec : ∀ u v, Step u v → μ v < μ u := by
    intro u v h
    induction h with
    | here v =>
      rw [hF, hF, hT, hT, hF]
      omega
    | there c _ ih =>
      cases c
      · rw [hF, hF]
        omega
      · rw [hT, hT]
        omega
  rintro ⟨w, hw⟩
  have key : ∀ n, μ (w n) + n ≤ μ (w 0) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have := dec _ _ (hw n)
      omega
  have := key (μ (w 0) + 1)
  omega

/-!
# Conclusion
Instead of a number that never changes, one that always drops, with the same bookkeeping: check a single move. What broke is that the obvious candidate, the length, goes up, so the number had to be designed for the rule.

# On paper
Define $\mu$ by recursion on words: $\mu(\varepsilon) = 0$, $\mu(Fv) = \mu(v) + 1$, $\mu(Tv) = 3\mu(v)$.

*Every move lowers $\mu$.* Suppose first that the move happens at the front, from $TFv$ to $FFTv$, and let $x = \mu(v)$. Then $\mu(TFv) = 3(x + 1) = 3x + 3$ and $\mu(FFTv) = 3x + 2$, which is smaller. If the move happens behind a first letter $c$, from $cu$ to $cv$, then $\mu(v) < \mu(u)$ by induction, and both $x \mapsto x + 1$ and $x \mapsto 3x$ preserve strict inequalities, so $\mu(cv) < \mu(cu)$.

Suppose that $w_0, w_1, \dots$ is an infinite sequence of moves. Then $\mu(w_n) + n \le \mu(w_0)$ for all $n$ by induction. For $n = \mu(w_0) + 1$ this gives $\mu(w_0) + 1 \le \mu(w_0)$, a contradiction. So the process always ends.
-/
