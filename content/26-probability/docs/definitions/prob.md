`prob A` is the uniform probability of the event `A`: the fraction `|A| / |Ω|` of outcomes in `A`.

    def prob {Ω : Type} [Fintype Ω] (A : Finset Ω) : ℚ := A.card / Fintype.card Ω

`Ω` is a finite type (the sample space), events are `Finset Ω`, and probabilities are rational
numbers. Use `unfold prob` to go back to the definition.
