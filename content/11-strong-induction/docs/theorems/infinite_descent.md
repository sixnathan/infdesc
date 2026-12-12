If every number with property `P` has a smaller one with property `P`, then no number has property `P`.

## Usage
```
infinite_descent P h : ∀ n, ¬ P n   -- h : ∀ n, P n → ∃ m < n, P m
infinite_descent _ step b hb        -- Lean infers P from step
```
