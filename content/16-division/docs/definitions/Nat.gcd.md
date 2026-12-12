The greatest common divisor of the natural numbers `a` and `b`.

## Usage
```
Nat.gcd_dvd_left a b  : Nat.gcd a b ∣ a
Nat.gcd_dvd_right a b : Nat.gcd a b ∣ b
Nat.dvd_gcd : k ∣ a → k ∣ b → k ∣ Nat.gcd a b
```

## Notes
- `Nat.gcd 0 b = b`, so `Nat.gcd 0 0 = 0`.
- To prove two gcds equal, `apply dvd_antisymm` and show each divides the other.
- For integers, `Int.gcd a b` is a natural number.
