Splits off the last term of a sum over `Finset.range (n + 1)`, writing it first.

## Usage
```
Finset.sum_range_succ_comm f n :
  ∑ x ∈ Finset.range (n + 1), f x = f n + ∑ x ∈ Finset.range n, f x
```

## Example
```
rw [Finset.sum_range_succ_comm, Finset.sum_range_succ_comm, Finset.range_zero, Finset.sum_empty]
```
