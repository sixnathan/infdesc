Moves a constant factor into or out of a sum.

## Usage
```
a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i
rw [← Finset.mul_sum]    -- pull the factor out
```
