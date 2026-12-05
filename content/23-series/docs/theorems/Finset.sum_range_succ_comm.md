`Finset.sum_range_succ_comm f n : ∑ x ∈ Finset.range (n + 1), f x = f n + ∑ x ∈ Finset.range n, f x` — split off the last term (written first).

Rewrite with it repeatedly to compute small sums: `rw [Finset.sum_range_succ_comm, Finset.sum_range_succ_comm, Finset.range_zero, Finset.sum_empty]`.
