`partialSum a n`: the sum of the first `n` terms, $a_0 + \cdots + a_{n-1}$.

## Usage
```
def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k
```
The series $\sum a_k$ converges to `L` when `ConvergesTo (partialSum a) L`.

## Notes
- `unfold partialSum` exposes the `∑`.
- `partialSum a 0 = 0`: use `Finset.range_zero` and `Finset.sum_empty`.
