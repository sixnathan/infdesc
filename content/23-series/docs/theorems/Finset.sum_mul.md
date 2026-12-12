Distributes a constant factor on the right over a finite sum.

## Usage
```
Finset.sum_mul s f c : (∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c
rw [Finset.sum_mul]      -- pushes c inside
rw [← Finset.sum_mul]    -- pulls c out
```
Type `\l` for ←.
