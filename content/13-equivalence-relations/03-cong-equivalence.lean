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

`n ∣ m` is an `∃`: it means `∃ k, m = n * k`. Take it apart with an `rintro` pattern, and build
it with `use`.
-/

/-- For every integer $n$, the relation $n \mid a - b$ is an equivalence relation on
$\mathbb{Z}$. -/
theorem cong_equivalence (n : ℤ) : Equivalence (fun a b : ℤ => n ∣ a - b) := by
  hint "There are three properties to prove."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Reflexive: which multiple of `n` is `a - a`?"
    hint (hidden := true) "`a - a = n * 0`, and `ring` checks that."
    hint (hidden := true) "Try `intro a`, then `use 0`, then `ring`."
    intro a
    use 0
    ring
  · hint "Symmetric: introduce `a` and `b`, and unpack the divisibility."
    hint (hidden := true) "Try `rintro a b ⟨k, hk⟩`."
    rintro a b ⟨k, hk⟩
    hint "Which multiple of `n` is `b - a`?"
    hint (hidden := true) "`b - a = n * (-k)`. `linarith` derives it from `hk`."
    hint (hidden := true) "Try `use -k` and then `linarith`."
    use -k
    linarith
  · hint "Transitive: introduce everything, and take both hypotheses apart."
    hint (hidden := true) "Try `rintro a b c ⟨k, hk⟩ ⟨l, hl⟩`."
    rintro a b c ⟨k, hk⟩ ⟨l, hl⟩
    hint "Which multiple of `n` is `a - c`?"
    hint (hidden := true) "`a - c = (a - b) + (b - c)`, so take `k + l`."
    hint (hidden := true) "Try `use k + l` and then `linarith`."
    use k + l
    linarith

/-!
# Conclusion

This result is now in your inventory as `cong_equivalence`.

# On paper
Write $a \sim b$ for $n \mid a - b$. Reflexive: $a - a = 0 = n \cdot 0$, so $a \sim a$. Symmetric: suppose $a \sim b$, say $a - b = nk$. Then $b - a = n(-k)$, so $b \sim a$. Transitive: suppose $a \sim b$ and $b \sim c$, say $a - b = nk$ and $b - c = n\ell$. Adding, $a - c = (a - b) + (b - c) = n(k + \ell)$, so $a \sim c$. Hence $\sim$ is an equivalence relation on $\mathbb{Z}$.
-/
