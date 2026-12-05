`Finset.sum_range_sub' f n : ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n` — telescoping with the differences the other way round.

If Lean cannot guess `f`, supply it: `rw [Finset.sum_range_sub' (fun k => 1 / ((k : ℝ) + 1))]`.
