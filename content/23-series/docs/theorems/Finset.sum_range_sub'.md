A telescoping sum with each difference the other way round.

## Usage
```
Finset.sum_range_sub' f n : ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n
```

## Notes
- If Lean can't guess `f`, supply it: `rw [Finset.sum_range_sub' (fun k => 1 / ((k : ℝ) + 1))]`.
