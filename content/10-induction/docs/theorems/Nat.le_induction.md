Induction from a base `m` other than `0`.

## Usage
```
induction n, hn using Nat.le_induction with    -- hn : m ≤ n
| base => ...            -- the statement for m
| succ k hk ih => ...    -- hk : m ≤ k, ih : the statement for k
```
