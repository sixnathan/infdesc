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
id: equivalence.iff-intro
title: If and only if
new_definitions: Iff
disabled_tactics: tauto
blocked_theorems: and_comm And.comm
---

# Intro

**Strategy (proving a biconditional).** Prove both directions separately: `p ↔ q` means
`(p → q) ∧ (q → p)`.

```
constructor
```

splits the goal `p ↔ q` into `p → q` and `q → p`.

Type `\iff` for ↔.
-/

variable (p q : Prop)

/-- $p \wedge q$ is logically equivalent to $q \wedge p$. -/
theorem equivalence_iff_intro : p ∧ q ↔ q ∧ p := by
  hint "How do you prove a biconditional?"
  hint (hidden := true) "Split it into its two directions."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "This direction assumes an `∧`. How do you use one?"
    hint (hidden := true) "Assume it and take it apart in one step."
    hint (hidden := true) "Try `rintro ⟨hp, hq⟩`."
    rintro ⟨hp, hq⟩
    hint "The goal is an `∧`. How do you prove one?"
    hint (hidden := true) "Try `constructor`, then `exact` each part."
    constructor
    · exact hq
    · exact hp
  · hint "This direction mirrors the first."
    hint (hidden := true) "Try `rintro ⟨hq, hp⟩`, then `constructor`."
    rintro ⟨hq, hp⟩
    constructor
    · exact hp
    · exact hq

/-!
# Conclusion

The two directions are often called (⇒) and (⇐), or “only if” and “if”.

# On paper

($\Rightarrow$) Suppose $p \wedge q$. Then $p$ and $q$ both hold, so $q \wedge p$.

($\Leftarrow$) Suppose $q \wedge p$. Then $q$ and $p$ both hold, so $p \wedge q$.

Since each side implies the other, $p \wedge q \Leftrightarrow q \wedge p$.
-/
