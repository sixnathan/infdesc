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
id: gym-var-1.completing-the-square
title: "Completing the square"
difficulty: 3
tags: injective surjective
family: Factoring through a map
needs: injections peano
---
-/

/-- A function $m : X \to Y$ is injective if and only if the following holds for all sets $A$, $B$, every surjection $e : A \to B$, and all $u : A \to X$, $v : B \to Y$ with $m(u(a)) = v(e(a))$ for all $a \in A$: there is exactly one $d : B \to X$ such that $d(e(a)) = u(a)$ for all $a \in A$ and $m(d(b)) = v(b)$ for all $b \in B$. -/
theorem gym_var1_completing_the_square {X Y : Type} (m : X → Y) :
    Function.Injective m ↔
      ∀ (A B : Type) (e : A → B) (u : A → X) (v : B → Y), Function.Surjective e →
        (∀ a, m (u a) = v (e a)) →
        ∃! d : B → X, (∀ a, d (e a) = u a) ∧ ∀ b, m (d b) = v b := by
  hint (hidden := true) "Draw the square: $A \\to B$ on top, $X \\to Y$ below, $u$ and $v$ downwards. $d$ is the diagonal. To define $d(b)$, how can you get from $b$ to an element of $X$?"
  hint (hidden := true) "($\\Rightarrow$) $d(b) = u(s(b))$ where $e(s(b)) = b$. Both conditions and uniqueness can be checked after applying $m$. ($\\Leftarrow$) Given $m(x) = m(x')$, you want a square in which $d$ would have to take both values $x$ and $x'$ at one point."
  hint (hidden := true) "($\\Leftarrow$) Let $A = \\{\\text{true}, \\text{false}\\}$, let $B$ have one element, and let $u$ take the values $x$ and $x'$. In Lean: `Bool`, `Unit` and `fun t => cond t x x'`."
  hint (hidden := true) "Try `constructor`, then `intro hm A B e u v he hsq` and `choose s hs using he`."
  constructor
  · intro hm A B e u v he hsq
    choose s hs using he
    have hd : ∀ b, m (u (s b)) = v b := by
      intro b
      rw [hsq, hs]
    use fun b => u (s b)
    constructor
    · constructor
      · intro a
        apply hm
        rw [hd, hsq]
      · exact hd
    · rintro d ⟨_, hd2⟩
      funext b
      apply hm
      rw [hd2, hd]
  · intro H x x' hxx
    obtain ⟨d, ⟨hd, _⟩, _⟩ := H Bool Unit (fun _ => ()) (fun t => cond t x x') (fun _ => m x)
      (by intro b; use true)
      (by
        intro t
        cases t
        · exact hxx.symm
        · rfl)
    have h1 : d () = x := hd true
    have h2 : d () = x' := hd false
    rw [← h1, h2]

/-!
# Conclusion
Both earlier questions at once: $d$ is an outer map for $u = d \circ e$ and an inner map for $v = m \circ d$. Surjectivity supplies the values, injectivity makes them consistent. And as before, small test sets recover injectivity from the property.

# On paper
($\Rightarrow$) Let $m$ be injective, and let $e, u, v$ be as described. For each $b$ choose $s(b) \in A$ with $e(s(b)) = b$, and let $d(b) = u(s(b))$. Then $m(d(b)) = m(u(s(b))) = v(e(s(b))) = v(b)$, the second condition. For $a \in A$ it follows that $m(d(e(a))) = v(e(a)) = m(u(a))$, so $d(e(a)) = u(a)$ because $m$ is injective: the first condition. If $d'$ also satisfies the conditions, then $m(d'(b)) = v(b) = m(d(b))$, so $d'(b) = d(b)$ for all $b$.

($\Leftarrow$) Suppose the property holds and $m(x) = m(x')$. Let $A = \{1, 2\}$, $B = \{*\}$, $e$ the only map, $u(1) = x$, $u(2) = x'$ and $v(*) = m(x)$. Then $e$ is surjective, $m(u(1)) = m(x) = v(*)$ and $m(u(2)) = m(x') = m(x) = v(*)$. So there is $d$ with $x = u(1) = d(*) = u(2) = x'$. Hence $m$ is injective.
-/
