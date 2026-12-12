The sum `f 0 + f 1 + ⋯ + f (n - 1)` of the first `n` values of `f : ℕ → ℕ`.

## Usage
```
sumBelow f 0       = 0                     -- sumBelow_zero
sumBelow f (n + 1) = sumBelow f n + f n    -- sumBelow_succ
```
For example $\sum_{i=0}^{n} i^2$ is `sumBelow (fun i => i ^ 2) (n + 1)`.

## Notes
- Mathlib's `∑`, used in later worlds, obeys the same two equations.
