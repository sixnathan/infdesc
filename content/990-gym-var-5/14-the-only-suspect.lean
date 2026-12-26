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
id: gym-var-5.the-only-suspect
title: "The only suspect"
difficulty: 3
tags: quantifiers logic
family: One witness for both
needs: equivalence
goal_form: intro hR
---
-/

/-- Let $R$ be a property that at least one element of $X$ has. The following are equivalent: (a) for all properties $P$ and $Q$: if some $x$ has $R$ and $P$, and some $x$ has $R$ and $Q$, then some $x$ has $R$, $P$ and $Q$; (b) exactly one element of $X$ has $R$. -/
theorem var5_the_only_suspect {X : Type} (R : X → Prop) :
    (∃ x, R x) → ((∀ P Q : X → Prop, (∃ x, R x ∧ P x) → (∃ x, R x ∧ Q x) → ∃ x, R x ∧ P x ∧ Q x) ↔ ∃! x, R x) := by
  hint (hidden := true) "Try `intro hR`."
  intro hR
  hint (hidden := true) "(a) $\\Rightarrow$ (b): suppose $a$ and $b$ both have $R$. Which $P$ and $Q$ would show that they are the same?"
  hint (hidden := true) "$P(x)$: $x = a$. $Q(x)$: $x = b$."
  hint (hidden := true) "Try `constructor`, `intro h`, `obtain ⟨a, ha⟩ := hR`, `refine ⟨a, ha, ?_⟩`, `intro b hb`."
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hR
    refine ⟨a, ha, ?_⟩
    intro b hb
    obtain ⟨x, _, h1, h2⟩ := h (fun x ↦ x = a) (fun x ↦ x = b) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact h2.symm.trans h1
  · rintro ⟨c, _, hu⟩ P Q ⟨x, hx, hp⟩ ⟨y, hy, hq⟩
    have e : x = y := (hu x hx).trans (hu y hy).symm
    rw [← e] at hq
    exact ⟨x, hx, hp, hq⟩

/-!
# Conclusion
"There is" can be shared between two statements exactly when there is no choice. For a function $f$, take $R(x)$: $f(x) = y$, and you get: $f[A] \cap f[B] \subseteq f[A \cap B]$ for all $A, B$ means that $f$ is injective.

# On paper
(a) $\Rightarrow$ (b): let $a$ have $R$, and let $b$ be any element with $R$. Use (a) for $P(x)$: $x = a$ and $Q(x)$: $x = b$. Some $x$ has $x = a$ and $x = b$, so $a = b$. (b) $\Rightarrow$ (a): let $x$ have $R$ and $P$, and $y$ have $R$ and $Q$. Only one element has $R$, so $x = y$, and it has all three.
-/
