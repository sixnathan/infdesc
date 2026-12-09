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
id: equivalence-relations.cong-equivalence
title: Congruence is an equivalence
provides: true
---

# Intro

Show that "`n` divides `a - b`" is an equivalence relation on `ℤ`.

* reflexive: `a - a = n * 0`;
* symmetric: if `a - b = n * k` then `b - a = n * (-k)`;
* transitive: if `a - b = n * k` and `b - c = n * l` then `a - c = n * (k + l)`.

For the algebra, `ring` proves identities, and `linarith` proves goals that follow linearly
from hypotheses (here, from `hk` and `hl`); both come from the Numbers world.
-/

/-- For every integer $n$, the relation $n \mid a - b$ is an equivalence relation on
$\mathbb{Z}$. -/
theorem cong_equivalence (n : ℤ) : Equivalence (fun a b : ℤ => n ∣ a - b) := by
  hint "`constructor` to get the three goals."
  constructor
  · hint "Reflexive: `intro a`, then `use 0`, then `ring`."
    intro a
    use 0
    ring
  · hint "Symmetric: unpack the hypothesis with `rintro a b ⟨k, hk⟩`."
    rintro a b ⟨k, hk⟩
    hint (hidden := true) "`use -k` and then `linarith`."
    use -k
    linarith
  · hint "Transitive: `rintro a b c ⟨k, hk⟩ ⟨l, hl⟩`."
    rintro a b c ⟨k, hk⟩ ⟨l, hl⟩
    hint (hidden := true) "`use k + l` and then `linarith`."
    use k + l
    linarith

/-!
# Conclusion

This result is now in your inventory as `cong_equivalence`.
-/
