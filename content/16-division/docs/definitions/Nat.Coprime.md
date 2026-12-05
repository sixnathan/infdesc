`Nat.Coprime a b`: `a` and `b` are coprime, i.e. `Nat.gcd a b = 1`.

It is defined as that equation, so `unfold Nat.Coprime` turns the goal or a hypothesis into `Nat.gcd a b = 1`.

Example: `Nat.Coprime n (n + 1)` for every `n`. Useful lemma: `Nat.Coprime.dvd_of_dvd_mul_left : Nat.Coprime k m → k ∣ m * n → k ∣ n`.
