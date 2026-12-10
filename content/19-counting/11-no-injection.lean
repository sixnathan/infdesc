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
id: counting.no-injection
title: No injection into a smaller set
disabled_tactics: decide simp
---

# Intro

Here is the pigeonhole principle in the language of functions: if $f : A \to B$ is injective,
then $|A| \le |B|$. So there is no injection from a 5-element set into a 4-element set.

`Fin n` is the type $\{0, 1, \ldots, n-1\}$ and `Fintype.card α` is the number of elements of a
finite type `α`. You will need

    Fintype.card_le_of_injective (f) : Function.Injective f → Fintype.card α ≤ Fintype.card β
    Fintype.card_fin : Fintype.card (Fin n) = n
-/

/-- No function $\{0,\ldots,4\} \to \{0,\ldots,3\}$ is injective. -/
theorem counting_no_injection (f : Fin 5 → Fin 4) : ¬ Function.Injective f := by
  hint "To prove a negation, assume the statement and derive a contradiction."
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint "An injection can't squeeze a bigger type into a smaller one. What does `{hf}` say about
  the sizes?"
  hint (hidden := true) "`Fintype.card_le_of_injective f {hf}` compares the sizes of the two
  types."
  hint (hidden := true) "Try `have h := Fintype.card_le_of_injective f {hf}`."
  have h := Fintype.card_le_of_injective f hf
  hint "Compute both sizes in `{h}`."
  hint (hidden := true) "`Fintype.card_fin` computes them; afterwards `{h}` is the absurd `5 ≤ 4`,
  and `omega` finishes."
  hint (hidden := true) "Try `rw [Fintype.card_fin, Fintype.card_fin] at {h}`, then `omega`."
  rw [Fintype.card_fin, Fintype.card_fin] at h
  omega

/-!
# Conclusion

The contrapositive is the form you used in the previous level: when $|A| > |B|$, every function
$A \to B$ has a collision.
-/
