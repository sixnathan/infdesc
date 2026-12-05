`Nat.dvd_gcd : k ∣ a → k ∣ b → k ∣ Nat.gcd a b`: every common divisor divides the gcd.

To prove `k ∣ Nat.gcd a b`, `apply Nat.dvd_gcd` and prove `k ∣ a` and `k ∣ b`.
