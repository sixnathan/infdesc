`Nat.lcm a b`: the least common multiple of `a` and `b`.

Characterised by

- `Nat.dvd_lcm_left a b : a ∣ Nat.lcm a b`
- `Nat.dvd_lcm_right a b : b ∣ Nat.lcm a b`
- `Nat.lcm_dvd : a ∣ m → b ∣ m → Nat.lcm a b ∣ m`

and related to the gcd by `Nat.gcd_mul_lcm a b : Nat.gcd a b * Nat.lcm a b = a * b`.
