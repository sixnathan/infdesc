Proves an inequality between two expressions of the same shape by comparing the parts that differ.

Use it for "since `x ≤ y`, also `x ^ 2 + 1 ≤ y ^ 2 + 1`".

## Example
```example
x y : ℝ
hx : 0 ≤ x
h : x ≤ y
⊢ x ^ 2 + 1 ≤ y ^ 2 + 1
---
gcongr
---
done
```

## Notes
- If it can't prove `x ≤ y` from your hypotheses, it leaves that as the goal.
- It may also ask for side conditions such as `0 ≤ x`. They matter: squaring doesn't preserve `≤` for negative numbers.
- It works for `+`, `-`, `*`, `/`, powers and sums.
