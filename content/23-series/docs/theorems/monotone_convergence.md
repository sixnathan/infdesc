`monotone_convergence s B hmono hbdd : ∃ L, ConvergesTo s L` — **monotone convergence theorem**: an increasing sequence (`hmono : ∀ n, s n ≤ s (n + 1)`) bounded above (`hbdd : ∀ n, s n ≤ B`) converges.

This expresses the completeness of `ℝ`; the game provides it (proved from Mathlib's version) rather than asking you to prove it. Typical use: `apply monotone_convergence (partialSum a) M`, leaving the two hypotheses as goals.
