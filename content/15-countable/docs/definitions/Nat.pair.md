`Nat.pair a b` is a single natural number encoding the pair `(a, b)`.

It numbers the points of the grid `ℕ × ℕ` one after another, so different pairs get different
numbers (`Nat.pair_eq_pair`). Mathlib also has `Nat.unpair`, which decodes the number again.
