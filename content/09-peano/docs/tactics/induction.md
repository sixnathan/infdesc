Proves a statement about every natural number from a base case and an induction step.

## Usage
```
induction n with
| zero => ...          -- goal: the statement for 0
| succ k ih => ...     -- ih : the statement for k; goal: for k + 1
induction n, hn using Nat.le_induction with    -- hn : a ≤ n
| base => ...          -- the statement for a
| succ k hk ih => ...
```

## Notes
- In the step, rewrite the goal until the statement for `k` appears, then use `ih`.
- For a more general `ih`, don't `intro` variables before `induction`.
- Strong induction: `induction n using Nat.strong_induction_on with | _ n ih => ...` gives `ih : ∀ m < n, P m`.
