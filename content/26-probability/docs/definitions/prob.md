The uniform probability of an event `A`: the fraction of outcomes that lie in `A`.

## Usage
```
def prob {Ω : Type} [Fintype Ω] (A : Finset Ω) : ℚ := A.card / Fintype.card Ω
unfold prob
```

## Notes
- `Ω` is a finite type, events are `Finset Ω`, and probabilities are rational numbers.
