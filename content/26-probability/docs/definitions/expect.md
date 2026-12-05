`expect X` is the expectation of the random variable `X : Ω → ℚ`: its average over all outcomes.

    def expect {Ω : Type} [Fintype Ω] (X : Ω → ℚ) : ℚ := (∑ ω, X ω) / Fintype.card Ω

`∑ ω, X ω` is the sum over every element of `Ω` (that is, over `Finset.univ`).
