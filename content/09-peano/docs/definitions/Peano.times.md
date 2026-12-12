Multiplication on `ℕ`, defined by recursion on the second argument, using `plus`.

## Usage
```
times m 0       = 0                     -- times_zero
times m (n + 1) = plus (times m n) m    -- times_succ
```

## Notes
- It is Lean's `*`: see `times_eq_mul`.
