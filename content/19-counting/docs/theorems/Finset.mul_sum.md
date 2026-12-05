Pull a constant factor out of (or into) a sum: `a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i`.

To pull the factor out, rewrite right to left: `rw [← Finset.mul_sum]`.
