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
id: equivalence.iff-elim
title: Using an equivalence
new_theorems: Iff.mp Iff.mpr
disabled_tactics: tauto
goal_form: intro h hnq
---

# Intro

If `h : s ↔ t`, its two directions are implications:

```
h.mp  : s → t
h.mpr : t → s
```

So `h.mp hs : t` whenever `hs : s`. Or split `h` like an ∧ with `obtain ⟨hst, hts⟩ := h`.
-/

variable (p q : Prop)

/-- If $p \Leftrightarrow q$ and $\neg q$, then $\neg p$. -/
theorem equivalence_iff_elim :
    (p ↔ q) → ¬q → ¬p := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h hnq`."
  intro h hnq
  hint "The goal is a negation. What may you assume?"
  hint (hidden := true) "Assume `p`."
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "Which hypothesis yields `False`, and what does it need?"
  hint (hidden := true) "`hnq` needs `q`. Get it from `hp` with `h.mp`."
  hint (hidden := true) "Try `exact hnq (h.mp hp)`."
  exact hnq (h.mp hp)

/-!
# Conclusion

`mp` stands for *modus ponens*, `mpr` for its reverse. Both names are everywhere in Lean.

# On paper

Assume $p \Leftrightarrow q$ and $\neg q$. To prove $\neg p$, suppose $p$. The forward direction of the equivalence, $p \Rightarrow q$, gives $q$, which contradicts $\neg q$. Hence $\neg p$.
-/
