The least common multiple of `a` and `b`.

## Usage
```
Nat.dvd_lcm_left a b  : a ∣ Nat.lcm a b
Nat.dvd_lcm_right a b : b ∣ Nat.lcm a b
Nat.lcm_dvd : a ∣ m → b ∣ m → Nat.lcm a b ∣ m
```

## Notes
- `Nat.gcd_mul_lcm a b : Nat.gcd a b * Nat.lcm a b = a * b`.
