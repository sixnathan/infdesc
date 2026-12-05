Proves equations that follow from the laws of algebra (commutativity, associativity, distributivity).

## Usage

```
ring
```

## Example

```
example (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
```

## Notes

- Works in `ℕ`, `ℤ`, `ℚ`, `ℝ` and other commutative rings.
- Ignores hypotheses: `rw` with them first, then call `ring`.
- Division is handled in `ℚ` and `ℝ` only when it is multiplication by a fixed inverse; for
  more complicated fractions see `field_simp`.
