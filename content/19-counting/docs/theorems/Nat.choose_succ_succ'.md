Pascal's rule.

## Usage
```
(n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)
rw [Nat.choose_succ_succ']
rw [Nat.choose_succ_succ' (n + 1) k]    -- pick an occurrence
```

## Notes
- Lean matches a numeral such as `2` as `1 + 1`, so this also rewrites `(n + 1).choose 2`.
