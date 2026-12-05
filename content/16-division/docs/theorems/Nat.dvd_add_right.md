`Nat.dvd_add_right (h : k ∣ m) : k ∣ m + n ↔ k ∣ n`: once `k` divides `m`, it divides `m + n` exactly when it divides `n`.

Example: `(Nat.dvd_add_right h).mp h'` turns `h' : k ∣ m + n` into `k ∣ n`.
