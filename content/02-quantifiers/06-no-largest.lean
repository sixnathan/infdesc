import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: quantifiers.no-largest
title: No largest natural number
new_theorems: Nat.lt_add_one
disabled_tactics: tauto
---

# Intro

Now some numbers. The statement below says: for every natural number `n` there is a natural
number `m` bigger than `n`. In other words, there is no largest natural number.

The informal proof: let `n` be arbitrary, and take `m = n + 1`. Then `n < n + 1`.

For the last step you need a fact from Lean's library. The theorem `Nat.lt_add_one` says
`Nat.lt_add_one n : n < n + 1` for every natural number `n`. (It is now in your inventory.)

Lean writes the natural numbers as `Nat` here; later worlds will also write them as `ℕ`.
-/

/-- For every natural number $n$ there is a natural number $m$ with $n < m$. -/
theorem quantifiers_no_largest : ∀ n : Nat, ∃ m : Nat, n < m := by
  hint "Let `n` be arbitrary."
  hint (hidden := true) "Try `intro n`."
  intro n
  hint "Which number is bigger than `n`?"
  hint (hidden := true) "Try `use n + 1`."
  use n + 1
  hint "Use the library fact `Nat.lt_add_one`."
  hint (hidden := true) "Try `exact Nat.lt_add_one n`."
  exact Nat.lt_add_one n

/-!
# Conclusion

The order of quantifiers matters: the `m` may depend on `n`. Swapping them would give
`∃ m, ∀ n, n < m`, "some number is bigger than every number", which is false.
-/
