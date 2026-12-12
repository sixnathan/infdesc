`a` and `b` are coprime when their gcd is `1`.

## Usage
```
Nat.Coprime a b    -- means Nat.gcd a b = 1
unfold Nat.Coprime
```

## Example
```
Nat.Coprime n (n + 1)
```

## Notes
- To cancel a coprime factor, use `Nat.Coprime.dvd_of_dvd_mul_left`.
