Pascal's rule.

## Usage
```
choose_succ_succ n k : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)
rw [choose_succ_succ a b]    -- rewrites only (a + 1).choose (b + 1)
```
