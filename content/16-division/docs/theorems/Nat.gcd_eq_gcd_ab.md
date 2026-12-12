Bézout's lemma with explicit coefficients.

## Usage
```
Nat.gcd_eq_gcd_ab a b : ↑(Nat.gcd a b) = ↑a * Nat.gcdA a b + ↑b * Nat.gcdB a b
```

## Notes
- `Nat.gcdA a b` and `Nat.gcdB a b` are integers from the extended Euclidean algorithm.
- The arrows `↑` view natural numbers as integers.
