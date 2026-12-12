`ZMod n` is the integers modulo `n` (the book's `ℤ/nℤ`), a number system whose elements are the `n` congruence classes.

## Usage

```
(a : ZMod n)     -- the class of the integer a
ZMod.intCast_eq_intCast_iff a b n : (a : ZMod n) = (b : ZMod n) ↔ a ≡ b [ZMOD n]
```

## Notes

- Addition and multiplication work as usual, so `ring` works there.
- Example: in `ZMod 7`, `3 * 5 = 1`.
