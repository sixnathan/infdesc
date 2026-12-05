`Finset.sum_mul s f c : (∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c` — distribute a constant factor (on the right) over a finite sum.

`rw [Finset.sum_mul]` pushes the constant inside; `rw [← Finset.sum_mul]` pulls it out.
