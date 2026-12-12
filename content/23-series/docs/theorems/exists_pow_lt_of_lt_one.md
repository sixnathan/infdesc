Powers of a number below `1` eventually drop below any positive bound.

## Usage
```
exists_pow_lt_of_lt_one (ha : 0 < a) (hb : b < 1) : ∃ n : ℕ, b ^ n < a
```

## Example
```
exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)
```

## Notes
- With inline proofs, give their types so Lean knows `a` and `b`.
