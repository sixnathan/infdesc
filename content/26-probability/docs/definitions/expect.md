The expectation of a random variable `X : Ω → ℚ`: its average over all outcomes.

## Usage
```
def expect {Ω : Type} [Fintype Ω] (X : Ω → ℚ) : ℚ := (∑ ω, X ω) / Fintype.card Ω
unfold expect
```

## Notes
- `∑ ω, X ω` sums over every outcome, that is over `Finset.univ`.
