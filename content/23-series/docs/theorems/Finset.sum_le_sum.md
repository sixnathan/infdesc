Sums respect term-by-term inequalities.

## Usage
```
Finset.sum_le_sum : (∀ i ∈ s, f i ≤ g i) → ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i
apply Finset.sum_le_sum    -- then intro i hi
Finset.sum_le_sum (fun k _ => h k)
```
