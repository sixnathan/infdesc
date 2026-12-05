`sumBelow f n`: the sum `f 0 + f 1 + ⋯ + f (n - 1)` of the first `n` values of `f : ℕ → ℕ`.

Defined by recursion: `sumBelow f 0 = 0` and `sumBelow f (n + 1) = sumBelow f n + f n`
(`sumBelow_zero`, `sumBelow_succ`). For example $\sum_{i=0}^{n} i^2$ is
`sumBelow (fun i => i ^ 2) (n + 1)`. Later worlds use Mathlib's `∑` notation, which obeys
the same two equations.
