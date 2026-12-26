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
id: numbers.dvd-trans
title: Divisibility is transitive
blocked_theorems: Dvd.dvd.trans Int.dvd_trans
goal_form: intro h1 h2
---

# Intro

`a ∣ b` means `b = a * k` for some integer `k`. It is an `∃` in disguise, so `obtain` and `use`
work on it directly.
-/

/-- If $a \mid b$ and $b \mid c$, then $a \mid c$. -/
theorem numbers_dvd_trans (a b c : ℤ) :
    a ∣ b → b ∣ c → a ∣ c := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint "Take both divisibility hypotheses apart."
  hint (hidden := true) "Try `obtain ⟨k, hk⟩ := h1` and `obtain ⟨l, hl⟩ := h2`."
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  hint "Which multiple of `a` is `c`?"
  hint (hidden := true) "`c = b * l = (a * k) * l`."
  hint (hidden := true) "Try `use k * l`."
  use k * l
  hint "Your hypotheses say what `c` and `b` are."
  hint (hidden := true) "Try `rw [hl, hk]`, then `ring`."
  rw [hl, hk]
  ring

/-!
# Conclusion

Order matters in `rw [hl, hk]`: replacing `c` by `b * l` creates the `b` that `hk` then
replaces.

# On paper
Suppose $a \mid b$ and $b \mid c$. Then $b = ak$ and $c = bl$ for some integers $k$ and $l$. Substituting the first equation into the second,
$$c = (ak)l = a(kl),$$
and $kl$ is an integer, so $a \mid c$.
-/
