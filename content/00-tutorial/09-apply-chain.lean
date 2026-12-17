import GameKit

/-!
---
id: tutorial.apply-chain
title: A chain of reasons
---

# Intro

When the goal sits at the end of a chain of implications, `apply` walks back along it, one link
per step. With `f : A → B`, `g : B → C` and the goal `C`:

```
apply g     -- the goal C becomes B
apply f     -- the goal B becomes A
```

Keep going until the goal is something you have; then `exact` finishes.

Text after `--` is a *comment*: Lean ignores it. You may write comments in your proofs too.
-/


/-- If $P$, $P \Rightarrow Q$, $Q \Rightarrow R$ and $R \Rightarrow S$ hold, then $S$ holds. -/
theorem tutorial_apply_chain (P Q R S : Prop) (hp : P) (hpq : P → Q) (hqr : Q → R)
    (hrs : R → S) : S := by
  hint "Which hypothesis ends in `S`?"
  hint (hidden := true) "`hrs` ends in `S`. Apply it to step back to `R`."
  hint (hidden := true) "Try `apply hrs`."
  apply hrs
  hint "Now the goal is `R`. Which hypothesis ends in it?"
  hint (hidden := true) "Try `apply hqr`."
  apply hqr
  hint "One more link back."
  hint (hidden := true) "Try `apply hpq`."
  apply hpq
  hint "The goal is a hypothesis now."
  hint (hidden := true) "Try `exact hp`."
  exact hp

/-!
# Conclusion

Four lines backwards, or one line forwards: `exact hrs (hqr (hpq hp))`. Both are fine; pick the
one you find easier to read.

# On paper

To show $S$ it suffices, as $R \Rightarrow S$, to show $R$; for that, as $Q \Rightarrow R$, it
suffices to show $Q$; and for that, as $P \Rightarrow Q$, it suffices to show $P$, which holds by
hypothesis.
-/
