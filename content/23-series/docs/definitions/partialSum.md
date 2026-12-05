`partialSum a n`: the sum of the first `n` terms of the sequence `a`.

    def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

That is, $a_0 + a_1 + \cdots + a_{n-1}$; in particular `partialSum a 0 = 0`. The series
$\sum a_k$ converges to `L` when `ConvergesTo (partialSum a) L`.

`unfold partialSum` exposes the `∑`; then work with `Finset.range_zero`, `Finset.sum_empty`,
`Finset.sum_range_succ_comm`, `Finset.sum_le_sum`, `Finset.sum_mul` and the
telescoping lemmas `Finset.sum_range_sub`, `Finset.sum_range_sub'`.
