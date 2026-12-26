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
id: numbers.unfold
title: Odd numbers
new_tactics: unfold
new_definitions: Odd Even
blocked_theorems: odd_add_two
goal_form: intro h
---

# Intro

**Definition.** An integer $n$ is *even* if $n = 2k$ for some integer $k$, and *odd* if
$n = 2k + 1$ for some integer $k$. Both are existence statements. For example $7 = 2 \cdot 3 + 1$ is
odd and $-4 = 2 \cdot (-2)$ is even. Lean calls these `Odd n` and `Even n`.

```
unfold Even at h'
```

replaces `Even` by its meaning, `∃ r, a = r + r`, in `h'`. Add `⊢` to the list to unfold the goal
too. `Odd` unfolds the same way.

Type `\|-` for ⊢.
-/

/-- If $n$ is odd, then $n + 2$ is odd. -/
theorem numbers_unfold (n : ℤ) :
    Odd n → Odd (n + 2) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "`Odd` hides its meaning. Can you make it visible?"
  hint (hidden := true) "Try `unfold Odd at h ⊢`."
  unfold Odd at h ⊢
  hint "`h` is an `∃`. Name the `k` it provides."
  hint (hidden := true) "Try `obtain ⟨k, hk⟩ := h`."
  obtain ⟨k, hk⟩ := h
  hint "Write `n + 2` as `2 * m + 1`. What is `m`?"
  hint (hidden := true) "`n + 2 = 2k + 3 = 2(k + 1) + 1`."
  hint (hidden := true) "Try `use k + 1`."
  use k + 1
  hint "The goal mentions `n`, and `hk` says what `n` is."
  hint (hidden := true) "Substitute `hk`, then finish with algebra."
  hint (hidden := true) "Try `rw [hk]`, then `ring`."
  rw [hk]
  ring

/-!
# Conclusion

`obtain` and `use` work without `unfold`, since Lean unfolds definitions when it needs to.
`unfold` shows you the hidden `∃`.

# On paper
Since $n$ is odd, $n = 2k + 1$ for some integer $k$. Then
$$n + 2 = 2k + 3 = 2(k + 1) + 1,$$
and $k + 1$ is an integer, so $n + 2$ is odd.
-/
