Encodes the pair `(a, b)` as a single natural number.

## Usage

```
Nat.pair a b : ℕ
Nat.pair_eq_pair : Nat.pair a b = Nat.pair c d ↔ a = c ∧ b = d
```

## Notes

- `Nat.unpair` decodes the number again.
