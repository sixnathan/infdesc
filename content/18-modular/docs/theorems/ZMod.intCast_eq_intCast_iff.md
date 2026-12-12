Two integers have the same class in `ZMod n` exactly when they are congruent modulo `n`.

## Usage

```
ZMod.intCast_eq_intCast_iff a b n : (a : ZMod n) = (b : ZMod n) ↔ a ≡ b [ZMOD n]
```

## Notes

- The modulus `n` is a natural number, so it appears as `↑n` on the right.
