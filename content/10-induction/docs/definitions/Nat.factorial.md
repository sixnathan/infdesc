The product $1 \cdot 2 \cdots n$, with $0! = 1$.

## Usage
```
0 ! = 1                      -- factorial_zero
(n + 1) ! = (n + 1) * n !    -- factorial_succ
```

## Notes
- `n !` is `Nat.factorial n`. It needs `open Nat` and a space before `!`.
