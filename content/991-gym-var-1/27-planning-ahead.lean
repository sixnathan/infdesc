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
id: gym-var-1.planning-ahead
title: "Bob plans ahead"
difficulty: 2
tags: quantifiers negation choice
family: The order of the quantifiers
needs: injections
---
-/

/-- Ann and Bob move in turn: Ann chooses $a \in A$, Bob $b \in B$, Ann $c \in C$, Bob $d \in D$. Ann wins if $W(a,b,c,d)$. A plan for Bob consists of functions $f : A \to B$ and $g : A \times C \to D$, which tell him to answer $a$ by $f(a)$ and then $c$ by $g(a,c)$. Ann can always win, that is, $\exists a\, \forall b\, \exists c\, \forall d\; W(a,b,c,d)$, if and only if against every plan $f, g$ there are $a$ and $c$ with $W(a, f(a), c, g(a,c))$. -/
theorem gym_var1_planning_ahead {A B C D : Type} (W : A → B → C → D → Prop) :
    (∃ a, ∀ b, ∃ c, ∀ d, W a b c d) ↔
      ∀ (f : A → B) (g : A → C → D), ∃ a c, W a (f a) c (g a c) := by
  hint (hidden := true) "Ann's moves on the right may depend on Bob's whole plan, on the left they may not. Which direction is the surprising one? What does it mean that Ann can *not* always win?"
  hint (hidden := true) "Negate the left side completely: for every $a$ there is $b$ such that for every $c$ there is $d$ with $\\neg W(a,b,c,d)$. Read this as a plan for Bob."
  hint (hidden := true) "Choose $f(a)$ to be such a $b$, and $g(a,c)$ to be such a $d$. This plan never loses."
  hint (hidden := true) "Try `constructor`. In the second part: `intro h`, `by_contra hno`, `push Not at hno`, and then `choose`."
  constructor
  · rintro ⟨a, ha⟩ f g
    obtain ⟨c, hc⟩ := ha (f a)
    use a, c
    exact hc (g a c)
  · intro h
    by_contra hno
    push Not at hno
    choose f g hfg using hno
    obtain ⟨a, c, hac⟩ := h f g
    exact hfg a c hac

/-!
# Conclusion
No thresholds here, and arbitrary sets. Still a swap: "for every plan there is a move" became "there is a move for every reply". It is always allowed, because a plan $f$ is a whole *function*: $\forall f\,\exists a$ is much stronger than $\forall b\,\exists a$.

# On paper
($\Rightarrow$) Let $a$ be such that for every $b$ there is $c$ with $W(a,b,c,d)$ for all $d$. Let $f, g$ be a plan. For $b = f(a)$ there is $c$ such that $W(a, f(a), c, d)$ for all $d$, in particular for $d = g(a,c)$.

($\Leftarrow$) Suppose the left side is false. Then for every $a \in A$ there is $b \in B$ such that for every $c \in C$ there is $d \in D$ with $\neg W(a,b,c,d)$. For each $a$ choose such a $b$ and call it $f(a)$. For this $b = f(a)$ and each $c$, choose such a $d$ and call it $g(a,c)$. Now $f, g$ is a plan with $\neg W(a, f(a), c, g(a,c))$ for all $a$ and $c$. So the right side is false too.
-/
