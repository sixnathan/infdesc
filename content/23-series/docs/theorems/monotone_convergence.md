*Monotone convergence theorem*: an increasing sequence that is bounded above converges.

## Usage
```
monotone_convergence s B hmono hbdd : ∃ L, ConvergesTo s L
apply monotone_convergence (partialSum a) M    -- leaves hmono and hbdd as goals
```
for `hmono : ∀ n, s n ≤ s (n + 1)` and `hbdd : ∀ n, s n ≤ B`.

## Notes
- This is the completeness of `ℝ`. The game provides it, proved from Mathlib's version.
