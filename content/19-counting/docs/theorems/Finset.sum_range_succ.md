Peels off the last term of a sum over `range`.

## Usage
```
∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n
rw [Finset.sum_range_succ]
```

## Notes
- The key step when proving facts about sums by induction on `n`.
