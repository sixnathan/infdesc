Powers of a positive base grow with the exponent.

```
Nat.pow_le_pow_right : 0 < b → n ≤ m → b ^ n ≤ b ^ m
```

## Example
```
Nat.pow_le_pow_right (by omega) h : 2 ^ n ≤ 2 ^ m   -- h : n ≤ m
```
