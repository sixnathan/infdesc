`a ≡ b [ZMOD n]`: `a` and `b` have the same remainder on division by `n`.

## Usage

```
rw [Int.modEq_iff_dvd]   -- a ≡ b [ZMOD n] becomes n ∣ b - a
```

Type `\equiv` for ≡.

## Notes

- Defined as `a % n = b % n`. The divisibility form is usually easier to work with.
