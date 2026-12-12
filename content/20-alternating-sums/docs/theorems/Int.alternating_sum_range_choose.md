The alternating sum of a row of Pascal's triangle: for `n ≥ 1`, even and odd subsets balance.

## Usage
```
∑ m ∈ range (n + 1), (-1) ^ m * ↑(n.choose m) = if n = 0 then 1 else 0
rw [Int.alternating_sum_range_choose]
```
