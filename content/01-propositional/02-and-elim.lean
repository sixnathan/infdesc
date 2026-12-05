import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: propositional.and-elim
title: Using "and"
new_tactics: obtain
---

# Intro

**Strategy (assuming a conjunction).** If you know `p ∧ q`, then you know `p`, and you also
know `q`. You may use either one.

In Lean, if `h : p ∧ q` is a hypothesis, then

```
obtain ⟨hp, hq⟩ := h
```

takes `h` apart into two new hypotheses, `hp : p` and `hq : q`. You choose the names inside
the angle brackets `⟨ ⟩` (type `\<` and `\>`).

Here you know `p ∧ q` and must prove `q ∧ p`: take the hypothesis apart, then put the pieces
back together in the other order.
-/

/-- Conjunction is symmetric: if $p \wedge q$ then $q \wedge p$. -/
theorem propositional_and_elim (p q : Prop) (h : p ∧ q) : q ∧ p := by
  hint "First take `h` apart into its two halves."
  hint (hidden := true) "Try `obtain ⟨hp, hq⟩ := h`."
  obtain ⟨hp, hq⟩ := h
  hint "Now you have both halves. Split the goal with `constructor`."
  constructor
  · exact hq
  · exact hp

/-!
# Conclusion

Proving a conjunction (`constructor`) and using one (`obtain`) are mirror images: one builds
a pair, the other takes a pair apart.
-/
