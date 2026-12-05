`↑(Finset.range n) = Set.Iio n`: viewed as a set, `range n` is the set of numbers below `n`.

Handy with `simp only [Finset.coe_range, Set.mem_Iio]` to turn `x ∈ ↑(Finset.range n)` into
`x < n`.
