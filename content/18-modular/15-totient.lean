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
id: modular.totient
title: Euler's totient function
new_definitions: Nat.totient
new_theorems: Nat.totient_eq_card_coprime Finset.card_erase_of_mem
blocked_theorems: Nat.totient_prime Nat.totient_eq_iff_prime ZMod.card_units
goal_form: intro hp
---

# Intro

**Definition.** The *totient* `φ(n)` counts the `k` with `0 ≤ k < n` that are coprime to `n`.
For example `φ(6) = 2`, from `1` and `5`. It replaces `p - 1` in Fermat's theorem when the
modulus is composite. Lean's definition unfolds to the size of a finite set, and two facts
count sizes:

```
Nat.totient_eq_card_coprime n : φ n = {a ∈ Finset.range n | n.Coprime a}.card
Finset.card_erase_of_mem : a ∈ s → (s.erase a).card = s.card - 1
Finset.card_range n : (Finset.range n).card = n
```

Type `\phi` for φ.
-/

open scoped Nat

/-- If $p$ is prime, then $\varphi(p) = p - 1$. -/
theorem modular_totient (p : ℕ) :
    Nat.Prime p → φ p = p - 1 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "Turn `φ p` into the size of a finite set."
  hint (hidden := true) "Try `rw [Nat.totient_eq_card_coprime]`."
  rw [Nat.totient_eq_card_coprime]
  hint "Which `a < p` are coprime to the prime `p`?"
  hint (hidden := true) "All but `0`: the set is `(Finset.range p).erase 0`."
  hint (hidden := true) "State it: `have h : {a ∈ Finset.range p | p.Coprime a} = (Finset.range p).erase 0 := by`."
  have h : {a ∈ Finset.range p | p.Coprime a} = (Finset.range p).erase 0 := by
    hint "Compare the two sets element by element."
    hint (hidden := true) "Try `ext a`, then `simp`."
    ext a
    simp
    hint "Coprime to the prime `p` means not divisible by `p`."
    hint (hidden := true) "Try `rw [Nat.Prime.coprime_iff_not_dvd hp]`, then `constructor`."
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    constructor
    · hint "If `a = 0`, then `p ∣ a`."
      hint (hidden := true) "Try `rintro ⟨h1, h2⟩`, `refine ⟨?_, h1⟩`, `rintro rfl`, `exact h2 (dvd_zero p)`."
      rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rintro rfl
      exact h2 (dvd_zero p)
    · hint "If `p ∣ a` and `0 < a`, then `p ≤ a`: `Nat.le_of_dvd`."
      hint (hidden := true) "Try `rintro ⟨h1, h2⟩`, `refine ⟨h2, ?_⟩`, `intro h`, `have := Nat.le_of_dvd (by omega) h`, `omega`."
      rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
  hint "Now count the elements of `(Finset.range p).erase 0`."
  hint (hidden := true) "Try `rw [h, Finset.card_erase_of_mem, Finset.card_range]`."
  rw [h, Finset.card_erase_of_mem, Finset.card_range]
  hint "Left: `0 ∈ Finset.range p`. `simp` turns it into `0 < p`."
  hint (hidden := true) "Try `simp`, then `exact hp.pos`."
  simp
  exact hp.pos

/-!
# Conclusion

The book's Example 7.3.27: `φ(7) = 6`, `φ(13) = 12`. Composite numbers have smaller totients,
such as `φ(6) = 2` and `φ(100) = 40`.

# On paper

By definition $\varphi(p)$ counts the $k$ with $0 \le k < p$ and $\gcd(p, k) = 1$. We show these
are exactly $1, 2, \ldots, p - 1$, so that $\varphi(p) = p - 1$.

The number $k = 0$ is excluded, since $\gcd(p, 0) = p \ne 1$. If $0 < k < p$, then $p \nmid k$,
since a positive multiple of $p$ is at least $p$. As $p$ is prime, its only positive divisors are
$1$ and $p$, so $\gcd(p, k) = 1$. Hence exactly the $p - 1$ numbers $1, \ldots, p - 1$ are
counted.
-/
