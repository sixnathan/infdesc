import GameKit

/-!
---
id: tutorial.nested
title: One step after another
---

# Intro

In algebra, $g(f(x))$ applies $f$ first, then $g$ to the result. Lean writes it `g (f x)`: the
brackets say which application happens inside.

So with `f : A → B`, `g : B → C` and `ha : A`:

- `f ha` is a proof of `B`,
- `g (f ha)` is a proof of `C`.

Without the brackets, `g f ha` would feed `g` two inputs, `f` and `ha`, which is not what you
mean.
-/


/-- If $P$, $P \Rightarrow Q$ and $Q \Rightarrow R$ hold, then $R$ holds. -/
theorem tutorial_nested (P Q R : Prop) (hp : P) (hpq : P → Q) (hqr : Q → R) : R := by
  hint "Which hypothesis ends in `R`? What input does it need, and how do you get one?"
  hint (hidden := true) "`hqr` needs a proof of `Q`, and `hpq hp` is one."
  hint (hidden := true) "Try `exact hqr (hpq hp)`."
  exact hqr (hpq hp)

/-!
# Conclusion

Read a term like `hqr (hpq hp)` from the inside out: `hpq hp` proves `Q`, and `hqr` turns that
into `R`.

# On paper

Since $P$ holds and $P \Rightarrow Q$, we have $Q$. Since $Q$ holds and $Q \Rightarrow R$, we
have $R$.
-/
