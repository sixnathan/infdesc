A stronger `linarith` that also multiplies hypotheses together, for some non-linear goals.

## Usage
```
nlinarith
nlinarith [sq_nonneg (x - y), h]     -- supply key facts
```

## Notes
- Much slower than `linarith`. It works best given the right square or product.
