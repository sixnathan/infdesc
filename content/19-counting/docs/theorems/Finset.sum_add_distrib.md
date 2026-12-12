Splits a sum of sums, or merges two sums over the same finset.

## Usage
```
∑ i ∈ s, (f i + g i) = ∑ i ∈ s, f i + ∑ i ∈ s, g i
rw [Finset.sum_add_distrib]      -- split
rw [← Finset.sum_add_distrib]    -- merge
```
