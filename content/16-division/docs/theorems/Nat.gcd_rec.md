`Nat.gcd_rec m n : Nat.gcd m n = Nat.gcd (n % m) m`: one step of the Euclidean algorithm.

Example: `Nat.gcd 18 252 = Nat.gcd 0 18 = 18` after one step, since `252 % 18 = 0`.
