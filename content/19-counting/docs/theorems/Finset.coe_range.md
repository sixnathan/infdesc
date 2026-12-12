Viewed as a set, `Finset.range n` is the set of numbers below `n`.

## Usage
```
↑(Finset.range n) = Set.Iio n
simp only [Finset.coe_range, Set.mem_Iio]   -- x ∈ ↑(Finset.range n) becomes x < n
```
