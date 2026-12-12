Division with remainder.

## Usage
```
Nat.div_add_mod a b : b * (a / b) + a % b = a
```

## Notes
- `a / b` is the quotient, rounded down, and `a % b` the remainder.
- With `Nat.mod_lt` this is the division theorem.
