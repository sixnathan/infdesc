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
id: countable.pairs
title: Pairs of naturals
new_definitions: Nat.pair
new_theorems: Nat.pair_eq_pair
blocked_theorems: instCountableProd countable_prod_swap Encodable.countable countable_of_Lindelof_of_discrete inferInstance not_uncountable_iff Cardinal.mk_le_aleph0_iff
---

# Intro

`ℕ × ℕ` is an infinite grid. Cantor walked it along diagonals, `(0,0), (0,1), (1,0), (0,2), …`,
numbering the points as he went. Mathlib's `Nat.pair a b` numbers the grid too, and no two pairs
share a number:

```
Nat.pair_eq_pair : Nat.pair a b = Nat.pair c d ↔ a = c ∧ b = d
```

`p.1` and `p.2` are the coordinates of a pair `p`, and the pattern `⟨a, b⟩` splits it.
-/

/-- $\mathbb{N} \times \mathbb{N}$ is countable. -/
theorem countable_pairs : Countable (ℕ × ℕ) := by
  hint "Start as usual by unfolding `Countable`."
  hint (hidden := true) "Try `rw [countable_iff_exists_injective]`."
  rw [countable_iff_exists_injective]
  hint "Which new definition turns a pair into a single number?"
  hint (hidden := true) "Send `p` to `Nat.pair p.1 p.2`."
  hint (hidden := true) "Try `use fun p => Nat.pair p.1 p.2`."
  use fun p => Nat.pair p.1 p.2
  hint "Take two pairs with the same label, split into coordinates."
  hint (hidden := true) "Try `rintro ⟨a, b⟩ ⟨c, d⟩ h`."
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  hint "What does `h` say about the coordinates?"
  hint (hidden := true) "Try `rw [Nat.pair_eq_pair] at h`."
  rw [Nat.pair_eq_pair] at h
  hint "Substitute both equations in `h` away."
  hint (hidden := true) "Try `obtain ⟨rfl, rfl⟩ := h`."
  obtain ⟨rfl, rfl⟩ := h
  hint (hidden := true) "Both sides are `(a, b)`. Try `rfl`."
  rfl

/-!
# Conclusion

`rfl` as a pattern in `obtain` substitutes the equation everywhere. From now on Lean knows by
itself that `ℕ × ℕ` is countable.

# On paper
It suffices to find an injection $\mathbb{N} \times \mathbb{N} \to \mathbb{N}$. Take $\pi(a, b) = 2^a 3^b$ (any pairing function, such as numbering the grid along its diagonals, works the same way). Suppose $\pi(a, b) = \pi(c, d)$, that is, $2^a 3^b = 2^c 3^d$. By uniqueness of prime factorisation the exponents agree: $a = c$ and $b = d$. So $(a, b) = (c, d)$, and $\pi$ is injective. Hence $\mathbb{N} \times \mathbb{N}$ is countable.
-/
