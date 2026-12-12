A sequence that increases at each step is increasing overall.

## Usage
```
monotone_nat_of_le_succ hstep : Monotone s          -- hstep : ∀ n, s n ≤ s (n + 1)
monotone_nat_of_le_succ hstep hmn : s m ≤ s n       -- hmn : m ≤ n
```

## Notes
- `Monotone s` means `∀ a b, a ≤ b → s a ≤ s b`.
