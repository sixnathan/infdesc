`Finset.sum_le_sum : (∀ i ∈ s, f i ≤ g i) → ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i` — sums respect term-by-term inequalities.

Use `apply Finset.sum_le_sum` and then `intro i hi`, or give the term directly: `Finset.sum_le_sum (fun k _ => h k)`.
