A stronger `linarith` that also multiplies hypotheses together, for some non-linear goals.

## Usage

```
nlinarith
nlinarith [sq_nonneg (x - y), h]     -- supply key facts
```

## Example

```
example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]
```

## Notes

It is much slower than `linarith` and works best when you supply the right square or product.
