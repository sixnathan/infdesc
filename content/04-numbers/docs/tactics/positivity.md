Proves goals of the form `0 < e`, `0 ≤ e` or `e ≠ 0` from the shape of the expression `e`.

## Usage

```
positivity
```

## Example

```
example (x : ℝ) : 0 < x ^ 2 + 1 := by positivity
```

## Notes

It knows that squares and absolute values are non-negative, that sums and products of
positive things are positive, and so on. It does not use hypotheses such as `h : x > 1`
(except to know a variable is positive or non-negative); use `linarith` for those.
