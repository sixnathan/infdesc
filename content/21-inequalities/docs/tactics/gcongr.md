Proves an inequality between two expressions of the same shape by comparing the parts that differ.

## Usage
```
gcongr    -- x ^ 2 + 1 ≤ y ^ 2 + 1 reduces to x ≤ y
```

## Example
```
example (a b c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  gcongr
  linarith    -- the side goal 0 ≤ b
```

## Notes
- It closes the comparisons with hypotheses, and side conditions such as `0 ≤ x` with `positivity`.
- Works for `+`, `-`, `*`, `/`, powers, `∑` and `|·|`, with `≤` and `<`.
