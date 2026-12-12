Reads a sum backwards: as `j` runs over `0, …, n - 1`, so does `n - 1 - j`.

## Usage
```
∑ j ∈ range n, f (n - 1 - j) = ∑ j ∈ range n, f j
have h := Finset.sum_range_reflect (fun i => i) (n + 1)
```
