Proves a statement for every natural number: first for `0`, then for `k + 1` assuming it for `k`.

## Example
`ih` is the induction hypothesis. You choose both names after `succ`.
```example
n : ℕ
⊢ n < 2 ^ n
---
induction n with
| zero =>
  -- goal: 0 < 2 ^ 0
  norm_num
| succ k ih =>
  -- ih : k < 2 ^ k
  -- goal: k + 1 < 2 ^ (k + 1)
  rw [pow_succ]
  omega
---
done
```

## Other forms
```
-- start from a, with hn : a ≤ n
induction n, hn using Nat.le_induction with
| base => ...
| succ k hk ih => ...
-- strong induction, ih : ∀ m < n, P m
induction n using Nat.strong_induction_on with
| _ n ih => ...
```

## Notes
- In the step, rewrite the goal until the statement for `k` appears, then use `ih`.
- If `ih` is too weak, don't `intro` the other variables before `induction`.
