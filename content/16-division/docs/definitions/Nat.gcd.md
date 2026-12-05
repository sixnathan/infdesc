`Nat.gcd a b`: the greatest common divisor of the natural numbers `a` and `b`.

By convention `Nat.gcd 0 b = b`, so `Nat.gcd 0 0 = 0`. Lean computes it with the Euclidean algorithm (`Nat.gcd_rec`).

The three facts that characterise it:

- `Nat.gcd_dvd_left a b : Nat.gcd a b ∣ a`
- `Nat.gcd_dvd_right a b : Nat.gcd a b ∣ b`
- `Nat.dvd_gcd : k ∣ a → k ∣ b → k ∣ Nat.gcd a b`

To prove two gcd expressions equal, show each divides the other and apply `dvd_antisymm`.

For integers there is `Int.gcd a b`, which is a natural number.
