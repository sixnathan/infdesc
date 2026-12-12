A row of Pascal's triangle sums to a power of two.

## Usage
```
∑ m ∈ Finset.range (n + 1), n.choose m = 2 ^ n
rw [Nat.sum_range_choose]
```
