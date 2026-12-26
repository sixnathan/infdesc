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
id: gym-var-1.tables-with-all-rows
title: "A table that has every row"
difficulty: 3
tags: diagonal surjective general
family: Diagonal arguments
needs: countable
goal_form: intro hf hδ
---
-/

/-- Let $A$, $B$, $C$ be sets. Suppose $f : A \to B^C$ is surjective (a table with rows indexed by $A$, columns by $C$ and entries in $B$, in which every possible row occurs), and $\delta : C \to A$ is surjective (there are at least as many columns as rows). Then every function $t : B \to B$ has a fixed point, and any two elements of $B$ are equal. -/
theorem gym_var1_all_rows {A B C : Type} (f : A → C → B) (δ : C → A) :
    Function.Surjective f → ∀ (hδ : Function.Surjective δ), ((∀ t : B → B, ∃ b, t b = b) ∧ ∀ b b' : B, b = b') := by
  hint (hidden := true) "Try `intro hf hδ`."
  intro hf hδ
  hint (hidden := true) "Given $t$, you may write down any row you like, and it occurs in the table. Which row would force a fixed point? For the second part: which $t$ would be bad?"
  hint (hidden := true) "Change the entries on the diagonal with $t$. The diagonal entry in column $c$ is in row $\\delta(c)$."
  hint (hidden := true) "The row $c \\mapsto t(f(\\delta(c))(c))$ is $f(a)$ for some $a$, and $a = \\delta(c)$ for some $c$. Look at column $c$. For the second part, if $b \\neq b'$, let $t$ send $b$ to $b'$ and everything else to $b$."
  hint (hidden := true) "Prove the first part as a separate fact. Try `have fix : ∀ t : B → B, ∃ b, t b = b := by ...`."
  have fix : ∀ t : B → B, ∃ b, t b = b := by
    intro t
    obtain ⟨a, ha⟩ := hf (fun c => t (f (δ c) c))
    obtain ⟨c, hc⟩ := hδ a
    use f a c
    have h := congrFun ha c
    rw [hc] at h
    exact h.symm
  constructor
  · exact fix
  · intro b b'
    by_contra hne
    have hswap : ∀ x : B, ∃ y, (x = b → y = b') ∧ (x ≠ b → y = b) := by
      intro x
      by_cases hx : x = b
      · use b'
        tauto
      · use b
        tauto
    choose t ht using hswap
    obtain ⟨x, hx⟩ := fix t
    by_cases hxb : x = b
    · have h1 := (ht x).1 hxb
      apply hne
      rw [← hxb, ← hx, h1]
    · have h1 := (ht x).2 hxb
      apply hxb
      rw [← hx, h1]

/-!
# Conclusion
The general theorem (Lawvere's). With $B$ the two truth values and $t$ negation it is Cantor's theorem and the barber. "The $n$-th row at column $n$" became "row $\delta(c)$ at column $c$": $\delta$ is all that is needed to have a diagonal.

# On paper
*Fixed points.* Let $t : B \to B$. Define $g : C \to B$ by $g(c) = t\big(f(\delta(c))(c)\big)$. As $f$ is surjective, $g = f(a)$ for some $a \in A$. As $\delta$ is surjective, $a = \delta(c)$ for some $c \in C$. Then
$$f(a)(c) = g(c) = t\big(f(\delta(c))(c)\big) = t\big(f(a)(c)\big),$$
so $f(a)(c)$ is a fixed point of $t$.

*Any two elements are equal.* Suppose $b \neq b'$ in $B$. Define $t(b) = b'$ and $t(x) = b$ for every $x \neq b$. Then $t(b) = b' \neq b$, and $t(x) = b \neq x$ for $x \neq b$. So $t$ has no fixed point, contradicting the first part. Hence $b = b'$ for all $b, b' \in B$.
-/
