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
id: gym-var-5.reading-lists
title: "Reading lists"
difficulty: 2
tags: relations quantifiers
family: There is, inside there is
needs: relations
---
# Intro
`reach R A` is the set of all `y` with `R x y` for some `x ∈ A`.
-/

/-- Everything that some element of `A` is related to. -/
def reach {X Y : Type} (R : X → Y → Prop) (A : Set X) : Set Y := {y | ∃ x ∈ A, R x y}

/-- $R(x, y)$ means that paper $x$ cites $y$, and $S(y, z)$ that $y$ uses data set $z$. Say that $x$ *relies on* $z$ if $x$ cites something that uses $z$. For any set $A$ of papers, the data sets that papers in $A$ rely on are exactly those used by something that is cited in $A$. -/
theorem var5_reading_lists {X Y Z : Type} (R : X → Y → Prop) (S : Y → Z → Prop) (A : Set X) :
    reach (fun x z ↦ ∃ y, R x y ∧ S y z) A = reach S (reach R A) := by
  hint (hidden := true) "Both sides say \"there is\" twice, in a different order. Who is found first on each side?"
  hint (hidden := true) "On the left you get $x$ and then $y$. On the right you get $y$, and then the $x$ that explains why $y$ is there."
  hint (hidden := true) "Try `ext z`, `constructor`, `rintro ⟨x, hx, y, h1, h2⟩`."
  ext z
  constructor
  · rintro ⟨x, hx, y, h1, h2⟩
    exact ⟨y, ⟨x, hx, h1⟩, h2⟩
  · rintro ⟨y, ⟨x, hx, h1⟩, h2⟩
    exact ⟨x, hx, y, h1, h2⟩

/-!
# Conclusion
If every paper cited exactly one thing, $R$ and $S$ would be functions $f$ and $g$, and this would read $(g \circ f)[A] = g[f[A]]$.

# On paper
$z$ is on the left if there are $x \in A$ and $y$ with $R(x,y)$ and $S(y,z)$. It is on the right if there is $y$ with $S(y,z)$ such that $R(x,y)$ for some $x \in A$. Both say: there are $x \in A$ and $y$ with $R(x,y)$ and $S(y,z)$.
-/
